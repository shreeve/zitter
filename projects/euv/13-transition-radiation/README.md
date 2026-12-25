# 13 · Resonant transition radiation

[All 27 studies](../README.md) · Model · Revisit only with measured energy per electron and foil heat load. See [#14](../14-cherenkov/README.md) for a separate bulk escape calculation.

**Stop foil design.** A 17 mW calculation at 100 mA peak would need 29,412× more output even at continuous duty and perfect transfer.

[PASJ TUP070](https://www.pasj.jp/web_publish/pasj2016/proceedings/PDF/TUP0/TUP070.pdf) optimizes six Be foils at 15 MeV in the requested ±1% interval. The quoted current is peak. Treating it as average deliberately helps the proposal. The calculated conversion is about 1.13 × 10⁻⁸ before collecting a broad cone.

Do not multiply by the number of foils again. Interference is already in the authors' calculation. Maintaining yield at 100% collection would require about 2,941 A average, or 44 GW through the interaction. That is beam power, not necessarily wall consumption in a recovery system. Target loading, scattering, duty, and acceptance make this a poor production route.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
