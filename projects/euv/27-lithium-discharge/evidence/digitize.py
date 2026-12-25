"""Recover normalized pulse heights from the published raster. No network access.

Run with a local copy of Figure 3 as the sole argument. Requires ImageMagick 7.
Writes CSV to stdout. The recorded CSV is input to the offline replay.
"""
import csv
import hashlib
from pathlib import Path
import statistics
import subprocess
import sys

SHA = "ee758db9d05102c2a939f0564add915618fec18c675436bef31e204530792610"


def extract(pixels, size, cutoff):
    def patch(y, x):
        return b"".join(pixels[j*450+x:j*450+x+size] for j in range(y, y+size))

    def score(y, x, center):
        block = patch(y, x)
        return (sum(v < cutoff for v in block), -abs(x+offset-center), -sum(block))

    offset = (size-1)/2
    for i in range(51):
        center = 65 + 347*i/50
        start = round(center-offset)
        candidates = ((y, x) for y in range(65, 140) for x in range(start-1, start+2))
        y, x = max(candidates, key=lambda pos: score(*pos, center))
        count = score(y, x, center)[0]
        # Test marker footprint including antialiased edges, independently
        # of the black-core threshold used to locate the square.
        if sum(v < 155 for v in patch(y, x)) < size**2/2:
            raise ValueError(f"weak marker at index {i}")
        yield (i*5, x+offset, y+offset, count)


def main(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA:
        raise ValueError("Expected the original 450 × 333 feature3.jpg")
    pixels = subprocess.check_output(
        ["magick", "jpg:-", "-colorspace", "gray", "-depth", "8", "gray:-"], input=raw)
    if len(pixels) != 450*333:
        raise ValueError("Unexpected raster size")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["nominal_ms", "x_px", "y_px", "dark_pixel_count"])
    writer.writerows(extract(pixels, 5, 110))
    for size in (4, 5):
        for cutoff in (60, 110, 155):
            values = [264-row[2] for row in extract(pixels, size, cutoff)]
            cv = statistics.pstdev(values)/statistics.mean(values)
            print(f"{size} px, threshold {cutoff}, CV {cv:.4%}", file=sys.stderr)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
