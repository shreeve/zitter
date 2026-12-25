# What would justify further investment?

**First test the absolute 13.5 nm energy per accepted pulse.** Without a direct measurement, the projected yield and the assumed angular distribution can compensate for each other on paper. None of the sources below establishes a sustained 500 W result. The study uses published data and conditional models only.

[Published pulse trace and follow-up data](EVIDENCE.md) · [5 and 6 kHz acceptance thresholds](thresholds.csv)

## Evidence ledger

| Quantity | Evidence and use |
|---|---|
| 25 J stored, 0.76 J into 4π, 200 Hz, 0.25 s, 6% pulse variation | [Part II, calibration and repetition sections](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0003). A filtered diode and spectral corrections assigned 69% of the signal charge to the line. Flat grating reflectivity was assumed. The line fraction is already in the reported energy. Verify absolute calibration, duration, and angular distribution. |
| 0.38 sr, 91% gas transmission, 19 J residual, 0.081 J recovered | [Part II, future improvements and conclusion](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0003). The collector was a proposal. The optical paragraph uses 0.79 J, while the calibrated measurement states 0.76 J. We consistently use 0.76 J, which gives 23.0 mJ collected geometrically. The gas figure was for 10 cm of argon at 200 mTorr. A different path or vapor column needs new data. |
| 0.03 nm measured bandwidth, argon-only size tests up to 2,500 Hz | [Fomenkov et al., workshop report, sections 3–6, transcribed copy](https://paperzz.com/doc/8515498/2-fomenkov-13.5nm-characterization). Spectrometer resolution may limit the line measurement. The argon images cannot establish lithium yield, stability, or spot size at that rate. [2024 workshop, slides 6 and 17](https://euvlitho.com/2024/S5.pdf) describes erosion, reabsorption, and the competing requirements for excitation and ionization. |
| 5 sr, 660 mm diameter | [Fraunhofer collector study](https://www.euvlitho.com/2010/P23.pdf). A tin laser source used this scale of mirror. Peak reflectivity exceeded 65% in an inner region and reached a minimum near 59% further out. We choose 62% for sensitivity only. It is not a measured average for a lithium discharge. The [lithium contamination study](https://experts.illinois.edu/en/publications/plasma-cleaning-of-lithium-off-of-collector-optics-material-for-u/) motivates witness samples. |
| 3.3 mm² sr | [Historical joint requirements, Table 2.1](https://lab.semi.ac.cn/library/upload/files/2022/3/14101728150.pdf#page=60). A reference aperture for the radiance calculation. Replace with the actual tool's pupil and field acceptance. |

## Tests in spending order

1. **Measure angular yield first.** Record simultaneous calibrated energy in angular sectors at a known reference plane, the complete spectrum around 13.5 nm, source images, and timing. Compare the integral over the actual open angles with an independent energy detector. Report uncertainties shared across detectors. Do not infer 4π from a favorable sector. At 5 kHz and 90% duty the complete path requires at least 111.11 mJ per emitted pulse at the interface. With 45.7002% post-geometry throughput, the open angles must provide **243.13 mJ per pulse** before those losses. Stop scaling this case if the upper measurement bound falls short.
2. **Measure the coupled operating point.** Keep discharge identity, pulse timing, collection path, and detector calibration linked. Record input energy, net energy returned for the next pulse, gas transmission, and accepted EUV simultaneously. Compare recovery enabled and disabled under matched conditions. Correct for beginning and ending stored energy. A return measurement loses its value if the waveform change reduces accepted light more than the optical margin.
3. **Test endurance and compactness.** Track pupil clipping from source motion, blocked solid angle, spectral drift, filter and mirror transmission, lithium deposition, electrode erosion, and coolant heat removal. Record maintenance downtime and the as-installed footprint. At 5 kHz with 90% duty, eight hours represent 129.6 million shots. Report shift averages, dropouts, and moving-window dose variation separately. A brief burst is insufficient. Hardware work requires qualified pulsed-power and lithium-handling facilities.
4. **Decision.** Proceed to prototype costing only with a calibrated lower bound ≥500 W through the intended pupil over the agreed operating interval, spectral width ≤0.270 nm, and evidence for lifetime, site power, thermal management, and total size. If uncertainty straddles the target, improve the measurement before making an investment decision.

## Checking measured spectra

[measure.py](measure.py) consumes one calibrated, time-integrated spectrum **after** optical delivery and pupil acceptance. Supply ordered, contiguous bins using this exact header.

    lo_nm,hi_nm,energy_J,error_J

Energy is joules accumulated in that bin over the entire run. Error is an absolute bound in joules, including common calibration uncertainty. Supply actual elapsed seconds including interruptions and an absolute wavelength error in nm. For example, for an eight-hour run with an independently established 0.002 nm error,

    python3 -B measure.py /path/to/spectrum.csv --elapsed-s 28800 --shift-nm 0.002

Include guard bins beyond both band edges and enough spectral coverage to see other peaks. The lower energy bound includes only bins guaranteed inside the window. The upper bound includes every bin that could overlap. The width test uses energy density per nm and includes every bin that could exceed half of the peak, even across disjoint peaks. To pass, that entire span including calibration error must fit the window. A 0.027 nm maximum bin width is a screening choice. Narrower bins cannot fix inadequate instrument resolution. Bounds apply to the binned spectrum. Validate resolution, out-of-band rejection, and time-resolved behavior separately. The self-tests in [validate.py](validate.py) use synthetic data only.

[Return to the decision and calculated tables](README.md)
