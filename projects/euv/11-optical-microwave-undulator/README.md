# 11 · Optical and microwave undulators

[All 27 studies](../README.md) · Design · Check average beam current across the full duty cycle. [#20](../20-hybrid-electron-laser/README.md) accounts separately for a laser drive.

**Stop pulsed RF baseline.** Even 100% conversion of a generous 129 MeV electron budget gives only 193.5 W.

[IPAC 2017 MOPVA034](https://inspirehep.net/files/fb32899b4c8985b1fe985920834e304b) describes a compact mask-inspection proposal. Take the largest initial 4.376 pC in Table 1 at 11.424 GHz throughout every 250 ns pulse at 120 Hz, with no collimation losses and the entire beam at 129 MeV. The proposed RF is recovered from the beam. Do not double count it. The small duty factor 0.000030 dominates this screen.

The higher-charge 8.4× case discussed by the authors is speculative. At 50% transfer it needs above 61% of beam energy in band. Use a different duty cycle, gain process, and thermal design before revisiting it. For a laser undulator the incident wave also supplies energy. The [hybrid calculation](../20-hybrid-electron-laser/README.md) treats that process explicitly.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
