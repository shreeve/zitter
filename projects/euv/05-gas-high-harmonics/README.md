# 05 · Gas high harmonics

[All 27 studies](../README.md) · Experiment · Use the accepted photon flux as a control for [#23](../23-multicolor-harmonics/README.md) at equal total drive.

**Metrology only.** The reported photon flux gives 2.65 µW using the center photon energy. Perfect delivery would still need 189 million times that output.

The [visible-light HHG experiment](https://pubmed.ncbi.nlm.nih.gov/43064756/) reports 1.8 × 10¹¹ photons/s within the requested band using 516 nm driving light. Multiply by hc/λ. The in-band fraction is already applied. The dramatic improvement over prior work does not imply proportional scaling with pump power.

Even 1,000 identical emitters with perfect combining would generate only 2.65 mW. The grid varies source count and acceptance, ignoring phase mismatch and absorption. Focus on coherent imaging where flux at a small spot matters. Reverse the production decision only on a measured change in conversion physics or a deployment needing far less flux.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
