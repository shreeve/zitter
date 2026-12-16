# zitter

**A machine-checked audit of David Hestenes' zitter model of the electron.**

Hestenes reads the Dirac electron as a point charge circling at the speed of light on a helix of
radius `ħ/2m`, with a frame that turns at the zitter frequency `2m/ħ`. This project states the
model in the spacetime algebra and checks its mathematics in [Lean 4](https://lean-lang.org) with
[Mathlib](https://github.com/leanprover-community/mathlib4). Each physical assumption is a named
hypothesis, never an axiom, and every theorem rests only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`.

The paper, [*What the Dirac equation gives the zitter electron, and what it does not*](paper/zitter.pdf)
([source](paper/zitter.tex)), tells the story for physicists. The results are listed with a
one-line meaning in [THEOREMS.md](THEOREMS.md).

**How much does the quantum vacuum change the electron's magnetism?**
[*The electron magnetic moment in Lean*](paper/moment.pdf) ([source](paper/moment.tex),
[review questions](paper/moment-review.txt)) follows the QED calculation independently
of the zitter model. Supply the interaction rule and coupling. Lean takes the real
loop-energy integral with its three propagators to Schwinger's leading correction
**α/(2π)**. A [direct check using spin states](Zitter/BreitMeasurement.lean)
starts with the change in current when the electron spin is flipped. Combining
two spin directions with the charge signal reproduces the magnetic projection
at every loop momentum. In fact, a two-term form for the numerator can
fail before integration. [Either direction alone](Zitter/BreitAxis.lean)
works after integration. Lean proves why the difference cancels.

For one two-loop contribution Lean computes the four-dimensional polarization
loop, subtracts its zero-transfer charge response, and inserts its analytic continuation
into the original real-energy vertex. [The resulting theorem](Zitter/DressedMoment.lean)
checks the order of the limits. The familiar integral over a lepton-pair spectrum follows
from that calculation.

With published mass ratios and a coupling from rubidium recoil, the muon loop adds
**2.80424483 to 2.80424511 × 10⁻¹²** to the electron's anomaly. That is about 21.6
times the quoted experimental uncertainty on the *whole* magnetic ratio. The
experiment measures the sum. We use that measurement only to compare scales.

A separate test asks how much of the leading hadronic contribution can be recovered
from three weighted sums of collision data. At each fixed triple in a published
range, the unknown spectral shape can change the answer by **less than 0.86 parts
per million of that contribution**. Uncertainty in the sums themselves is much
larger. How much do two more sums help beyond [de Rafael's one-sum estimate](https://journals.aps.org/prd/pdf/10.1103/PhysRevD.102.056025#page=4)?
With the same two-pion cutoff and the 2018 errors treated as independent
intervals, [Lean proves](Zitter/HadronResolution.lean) that the tightest range
shrinks by **1.37% to 1.45%**. Changing only the overall strength of a single
spectrum already spans nearly the entire remaining range. The
[theorem guide](THEOREMS.md#electron-magnetic-moment) lists the assumptions.

[Armstrong's QED-dev](https://github.com/scottnarmstrong/QED-dev/tree/9a2ed7bcba779a9e8e3167b6f3a1da47db9c31e7)
reports independent Lean proofs of Schwinger's term and the complete two-loop
one-particle-irreducible Pauli coefficient. Here the spin readings and contour with
three separate denominators are checked directly. The two regulator schemes have
not been proved equivalent.

**When does a calculation lose digits to cancellation?**
[*Removing cancellation from a dispersion integral*](paper/dispersion.pdf)
([source](paper/dispersion.tex), [review questions](paper/chains-review.txt))
studies the signed spectrum of repeated vacuum-polarization insertions. Adding
large positive and negative pieces can hide a tiny answer. Lean proves exactly
which weights give the same answer using the support and known zero moments.
For the sum of electron, muon and tau loops, **powers 1 through 5 and 11** admit
a calculation with every piece nonnegative. At all other positive powers some
cancellation is unavoidable in that class. The result applies both at any
positive spacelike momentum and to the [integrated magnetic contribution](Zitter/ChainStaticCost.lean).
For electron loops alone every power works. A single optimal polynomial for a
given spectrum serves at all momenta and for the final integral.

If the spectrum itself is noisy, there is a separate question. How accurate
must one extra moment be to improve the worst possible error? Under a fixed
pointwise error bound, [the threshold](Zitter/ChainDecision.lean) is identical
for the whole family of momenta and for the magnetic integral. The proof
allows nonlinear estimators. A pair of opposite spectra gives exactly the
same observations and shows why no procedure can do better.

For example, at eight insertions, [numerical checks](scripts/check_chains.py)
put the worst-case amplification of relative integrand errors at about
**492** for the raw magnetic integral and **1.0234** after reweighting.
At eleven insertions the corresponding numbers are about 40,739 and exactly
one. The decimal estimates come from quadrature. These terms are far below
experimental resolution. The method makes a separate spectral check possible
even when direct subtraction loses digits. The positive spacelike integral
remains simpler when the complete loop function is available.

**How far does this family of corrections decrease?**
[*Vacuum-polarization chains in the electron magnetic moment*](paper/chains.pdf)
([source](paper/chains.tex)) connects either spin reading to every finite chain.
For the three leptons Lean puts the smallest term at **861 insertions** and
the sum of orders 6 through 862 between **5 and 6 × 10⁻²⁰**. A separate
[cutoff comparison](Zitter/ChainCertificate.lean) gives the same bounds on the
change from the first five orders. The uncut series diverges. These statements
cover this diagram family only. They give no error bound on the full QED anomaly.

A companion working draft, [*When can a free Dirac current trace a lightlike helix?*](paper/correlations.pdf)
([source](paper/correlations.tex)), examines how the same circle appears in different observables.
The rest velocity correlation rotates even with zero mean velocity. A coherent pair at
opposite four-momenta can reproduce the helix as a current streamline, but its real canonical
energy-momentum tensor then vanishes.

**A continuum of positive energies changes the answer.** The draft constructs a smooth,
normalizable free packet with an exact circular streamline of light speed and positive
local energy density at every finite time. Its density on the ring fades. Any positive
radius can be prescribed. The construction fixes neither the electron mass nor a preferred
radius. The ring has zero spatial volume, and the average probability in a fixed tube
around it tends to zero over long observation times at finite mean energy.

Lean checks the constituent equations, reduced angular and energy integrals, and local
observables. The spherical reduction, spatial localization and Fourier estimates are
proved on paper. All wave currents here are bilinears of commuting columns.

**Can the wave's own electric and magnetic fields select a mass or hold the charge
on that circle?** [*Energy, size and magnetic moment of classical Maxwell–Dirac
waves*](paper/self-field.pdf) ([source](paper/self-field.tex)) studies this
question without P1–P5. The coupled equations preserve the normalized charge under
a rescaling to any positive mass. Even the entire history of both fields, measured
in the wave's own mass units, is the same along this family.

**What would distinguish the sizes?** Doubling the mass doubles the signed
total energy and halves the current dipole at the corresponding time. Spin,
angular momentum and the moment in either choice of magneton stay fixed.
Choosing the absolute total energy as the reference scale gives the same
freedom. A ruler of independently known length changes the question. For a
given shape, counting the charge with weight 1/(1 + k²|x|²) at fixed k > 0
selects one size from a single reading strictly between zero and one. Using
a ruler that shrinks with the wave gives the same reading at every size.

**What does the measured electron mass buy us?** It marks one
tick on the ruler. Half the reduced Compton wavelength is
**193.0796 femtometers** using [CODATA 2022](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=46).
This is a unit of length. It says nothing by itself about an orbit.

We then hide the reference and use two measured frequencies of
positronium, a bound electron and positron. Their ratio gives the
electromagnetic coupling in a chosen approximation. Their absolute
frequencies supply the scale. The two leading formulas can fit
**any** positive pair. A separate lifetime test rejects that
approximation. Including terms through relative order α² gives
about **193.08 fm**, with input variations around 0.17 fm, and
agrees with the lifetime. This is a reconstruction from published
readings, including their experimental corrections.

**Could a symmetry choose the mass ratios?** Consider just three
numbers, the square roots of the charged-lepton masses. A polynomial
energy that treats them interchangeably needs degree at least six
for an isolated minimum at three different positive values. At
degree six one can fit any chosen triple. How simple can the
coefficients be if we require a specific pattern?

Lean checks a narrow version of that question. Give the energy
only terms of degree six and integer coefficients on the ordinary
monomials. Fix the sum and spread of the square roots. Use the
measured muon-to-electron mass ratio within one quoted uncertainty.
Under Koide’s exact empirical relation, the smallest possible
largest coefficient magnitude is **3,343**. With the spread
allowed to vary inside the stated mass intervals, it is **14**.
These minima are over fitted examples and concern the remaining
angle. They depend on the basis and the comparison windows.

See [*What fixes an electron length?*](paper/ruler.pdf)
([source](paper/ruler.tex)) for the measurements, assumptions,
proofs and examples. Both the absolute scale and the origin of
the ratios remain open.

**Can an interaction select a ruler?** Consider a separate quantum
model with a high-energy cutoff. In a [nonlinear gap equation](paper/gap.pdf)
([source](paper/gap.tex)) the answer is yes, conditionally. At zero
bare mass, each fixed finite cutoff has exactly one everywhere-positive
solution above the model's threshold. Scaling the cutoff scales the
mass along with it. Ordinary electromagnetism at its laboratory
strength is far below that threshold.

The proof keeps the full nonlinear denominator of this approximation.
It bounds the error in the usual exponential formula. As a test,
set the cutoff to the unreduced Planck energy and identify a Euclidean
mass crossing with the measured electron rest energy. The required
interaction is between **144.0001 and 144.014** times the laboratory
strength. Exactly 144 gives about **0.39046 MeV** numerically.
Fitting the three leptons requires decreasing increments in the strength.
The [chart and comparison](paper/gap.pdf#page=6) show what went in.
Neither the boundary nor a suitable interaction follows from the
spacetime algebra.

**What changes if the interaction runs?** In the
[screened model](paper/screening.pdf) ([source](paper/screening.tex))
the 1992 [Kondo–Nakatani linear equation](https://doi.org/10.1143/ptp/88.4.737)
reduces to Kummer's equation. The trick is to track an integral
of the mass function. The extra singularity disappears. The authors
reported no solution in known special functions. We have not
established priority for this reduction.

For the one-species nonlinear model, the limiting effective coupling
is determined by one zero of Tricomi's function. Its value,
**1.999534168** to nine decimal places, agrees with
[earlier numerical work](https://arxiv.org/pdf/hep-ph/0208074#page=144)
at five places. Lean proves a uniform error bound and existence for
two screening laws.

**How does it approach the limit?** Both the linear approximation
and the nonlinear model give the familiar square-root exponent.
The [leading correction](paper/screening.pdf#page=8) separates them.
Write T = log(Λ²/m²) and measure the distance in inverse coupling.
The nonlinear distance is asymptotic to **K exp(−T) T^(11/2)**.
The linear problem with a hard infrared cutoff gives **10 K exp(−T) T^(9/2)**
at equal T. Here K ≈ 0.000564535508 is fixed by the equation.
A small term in the nonlinear denominator [adds up throughout the
interval](paper/screening.pdf#page=10). No lepton mass enters this
theorem. [Kondo's early analysis](https://inspirehep.net/files/a5223ae9e97ba220961d3312dc69e827#page=6)
already gave the asymptotic linear modes and the mean-field exponent.

We also checked the nonlinear differential equation given by
[Roberts and Williams, Eqs. (4.14)–(4.18)](https://arxiv.org/pdf/hep-ph/9403224#page=47).
For the one-species case with regulator B(0), Lean proves
[the two formulations agree](paper/screening.pdf#page=16), including
the boundary conditions. Let Δ be the excess of their coupling
above its critical value. The exponent is 1/2, as the review reports.
**B(0)/Λ divided by √Δ tends to zero.** Multiplying that ratio by
|log Δ|^(11/4) gives a positive limit of about 64.62 in this convention.
The exact coefficient follows from the integral. The decimal is numerical.

The [forward calculation](paper/screening.pdf#page=14) gives
m/Λ ≈ exp((d−σ−s)/2) and the leading correction as s grows. Here
s is the low-energy inverse coupling in the same units as d,
and σ is the screening offset. The cutoff Λ is still an input.
At the same strength and cutoff, one screening law gives
**43.46%** of the other's mass. The familiar one-loop shift of 5/3
survives the nonlinear equation. With the Planck cutoff and twelve
times the laboratory strength, the two estimates are **0.23834**
and **0.54842 MeV**. The multiplier was chosen with the answer in view.
[No integer multiplier fits](paper/screening.pdf#page=15) any of the
three charged leptons in the tested prescriptions.

**Could charge fix the scale?** A separate [compact geometry test](paper/geometry.pdf)
([source](paper/geometry.tex)) uses one extra momentum for both mass
and charge. Its Dirac equation reduces to the charged equation in real
spacetime algebra. If gravity supplies the entire electromagnetic kinetic
term, a flat circle fixes a scale about **10²¹ too heavy**. Adding flat
directions preserves the obstruction.

On a curved product with untwisted spin and nonnegative weighted
scalar curvature, a charged electron would have to put **over 90%**
of its internal probability into **less than 10⁻⁴¹** of the volume.
For six internal dimensions with nonnegative Ricci curvature, the
space transverse to the charge orbits would have to span over **8.49 μm**,
with at least **two million** positive invariant scalar modes below
the electron mass. Whether a physical field has such excitations
depends on its dynamics. The note separates the Lean estimates from
the geometry used as input.

**Could the three charged leptons be consecutive levels?** On an
unfiltered momentum lattice the third mass would be at most the
muon mass plus two electron masses. On a single line even a fit
that skips levels needs at least 133 momentum vectors below the tau.

We [froze three tau-decay tests](https://github.com/shreeve/zitter/commit/56d947db431be8436ba3538cf133eb734f6ee1cc)
using the muon-to-electron mass ratio before consulting
[Belle II](https://arxiv.org/abs/2405.14625) for the comparison.
The data were public and the masses were known. The reflected lattice
and equal log gaps fail. Koide's empirical rule and the measured masses
give almost identical values in the tree calculation. The experiment
cannot distinguish them.

**Can a clock tell us the mass?** In calibrated units, take the real
pairing of the spinor with its kinetic time momentum, giving opposite
signs to its upper and lower halves. Its spatial integral averaged
over any finite interval is exactly m. This uses external time data.

**Can the wave tell us its mass if the potential is unknown?**
Take a local snapshot of the four components, preserving their
intensities and relative phases. Mathematically this gives the
unnormalized density matrix D = ψψ†. Include the rates at which
its entries change in time and in three spatial directions.

At any point where the current reaches light speed at nonzero
density, those data give m directly. This works for the general
minimally coupled Dirac equation. It needs no circular path or
return. The derivatives supply the external units.

For a complete history of D from an actual solution, allow an
arbitrary real potential and fix a nonzero charge. Either one
event determines m or **every mass fits**. In the latter case
even the complex wave can stay identical. A normalized example
uses just the upper two components. A constant shift in electric
potential offsets the mass change while the electric and magnetic
fields stay the same. Fixing the potential and the full complex
wave restores uniqueness. See [the inverse calculation](paper/self-field.pdf#page=16)
and [the external examples](paper/self-field.pdf#page=36).

**How thin can a cloud with spin be?** Imagine a stack of
transparent sheets. Each shows how much of the wave is there
and how much spin points up or down. Add these signed spin
readings, then divide by the value for complete alignment.
Call the magnitude of this fraction s. The more the spins
agree, the harder it is to squeeze the stack.

Measure the root mean square distance from a plane perpendicular
to this axis in units of r₀ = ℏ/(2|m|c). Call the **square**
of that number X. The minimally coupled Dirac equation gives

> X ≥ 2 [s + (1 − s) log(1 − s)].

For example, a thickness of one r₀ allows **less than 81.332%**
alignment. Full alignment requires at least √2 r₀ in rms
thickness. This measures spread along the spin axis, even if
the wave has no circulating current. It says nothing about the
radius of an individual orbit.

The test needs finite number and second moment, m ≠ 0 and
one timing condition. On a single slice the time component of
the axial current must have zero time derivative everywhere.
For a movie, that component only has to agree at the two ends
at each point. Use the entire movie for both sums. A known
thickness gives a lower bound on mass. No length is selected.

**Can we read mass without differentiating noisy data?**
Two weighted sums of entries of D suffice wherever the signed
imaginary overlap of the upper and lower pairs is nonzero.
The weights carry the units. For a snapshot with the timing
condition, net spin guarantees a working pair of bounded
sine and cosine weights. Without the condition, a single exact
starting wave in one fixed field can fit every mass.

**Is that thickness limit really the best possible?** Yes, if
we may choose the outside field. At every chosen spin fraction
there are normalized waves with zero spatial current arbitrarily
close to the limit. At half alignment the limiting thickness is
√(1 − log 2) r₀, about 0.554 r₀. Imagine tilting the arrows
sideways near the two ends of the stack. At zero projection
every arrow can point sideways and the stack can be as thin
as we like.

The fully aligned example is a case of
[Campos et al., equations (11)–(12)](https://arxiv.org/pdf/1705.02001#page=4).
The fields in these examples fail the Maxwell source equation
for their waves. See [the estimates and examples](paper/self-field.pdf#page=25).

**Does a finite wave stay perfectly polarized in its own field?**
In the classical coupled model a massive charged wave cannot do so
through any interval of positive duration. Even if each arrow gets to
choose up or down, full alignment would keep the density constant as
we step sideways. A finite cloud cannot fade out at its edges that way.
This rules out exact saturation. How close a finite wave can come
remains open.

**Where does a ruler tick show up?** Let the wave extend forever
in two directions. In a family of static electrostatic sheets the
maximum absolute slope of **log density** in the remaining direction
is exactly **1/r₀**. Think of measuring the steepest percentage change
in brightness per unit distance. Turning the brightness up everywhere
leaves the result unchanged. Stretching the distance scale stretches
the inferred ruler. A pair of distinct samples with unequal exact
densities always gives a length that is too large.
These sheets exist for every positive mass and have infinite total
number. They illustrate [how to read a scale](paper/self-field.pdf#page=30).
They cannot select an electron mass.

**What changes if the wave must generate its own field?**
The same local matrix D can reveal both the mass and the magnitude
of the charge, without a separate measurement of the field. On a
patch where the scalar density σ is nonzero, two equations have
the form K = q²j + mC. The three vectors K, j and C all come from
D in calibrated coordinates. Whenever two components give independent
equations, solve them for q² and m. These equations contain q², so they leave the sign of the charge open.

**Can a finite cloud hide the mass everywhere?**
Consider a wave that generates its own field, with nonzero charge,
steady number density and steady flow. Assume the density is
positive everywhere and has a finite integral. The phase, spin and
electromagnetic potential can still depend on time.

For any such smooth solution, **at most two small spacetime
neighborhoods determine the mass**, even if the charge is unknown.
Each patch records the full matrix D, including relative phases.
Either the first derivatives already work somewhere, or we can
start at any location and find a second independent equation on
the same time slice. In that second case the two equations give
the charge magnitude too. More generally the same two patches
can determine the magnitude whenever σ is nonzero somewhere.

Think of two unknown prices on a receipt. If every basket has
the same proportions, the totals give only one equation. The
field equations and finite total number rule out that fixed
proportion when the first test is silent.

Multiplying every entry of D by the same positive number leaves
the inferred mass unchanged. Changing the length and time units
does change it. This is a uniqueness theorem given a wave.
Existence of a finite coupled wave meeting all these hypotheses
is a separate question. See [the proof](paper/self-field.pdf#page=21).

Here is a test of how much information that takes. Imagine a sheet
that looks the same along its whole surface. Move a probe straight
through it. Two sheets can agree at the center in the wave, its
slope and its curvature, even with different masses and charges.
In a family of exact solutions the next derivative separates them.
The ordinary local test using just first derivatives is silent
throughout a neighborhood.

If the probe records only the **number density**, even the fifth
derivative can miss a factor of four in mass. These two sheets have
zero electric and magnetic fields at the center. The numbers are
ordinary spatial derivatives in the example's units.

| (mass, charge) | Density | 1st | 2nd | 3rd | 4th | 5th | 6th |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| (1, 2) | 1 | 1 | 1 | 1 | −15 | −79 | −191 |
| (4, 1) | 1 | 1 | 1 | 1 | −15 | −79 | −251 |

The equations admit both sheets on all of space. Each extends
forever sideways, with infinite total number. This tests what a
given wave can tell us about its parameters. The measurement needs
a ruler. The coupled equations still leave the absolute mass of
the electron open. See [the coupled calculation](paper/self-field.pdf#page=17).

Even when the wave never returns, a normalized charged wave cannot
assign one constant kinetic time rate to each of those two halves.
That would force the electric field times the density to have zero
divergence, which contradicts Gauss's law. An ordinary stationary
wave can have a varying kinetic rate because of the electric potential.

For a returning charged wave with positive m, put e = abs(E), let F
be the mean field energy, and let Ω be the rms kinetic time momentum.
Then e + F < Ω. With W± = √((Ω ± e)² − F²) we get

$$(W_+ - W_-)/2 < m < (W_+ + W_-)/2.$$

The width W− is positive. Setting it to zero would give m² = eΩ.
The field equations exclude that shortcut under these assumptions.

**What if both hands of the clock drift together?** Let the upper
and lower two-component waves turn at rates c+d and c−d. Allow c to
vary freely in space and time. A nonzero constant difference 2d is
still impossible for the whole wave, even briefly. This uses the
classical C² Maxwell–Dirac equations, nonzero coupling, and a finite,
nonzero charge integral at just one time. It covers 2m at positive
mass and leaves open oscillations of individual observables.

The test can be made using the local density matrix alone. Its
entries compare pairs of wave components and cancel any shared
phase. For each wave and interval there exist two entries at
chosen space-time points whose time derivatives jointly rule out
every nonzero constant d. The points and sensitivity can depend on
the wave. The original free pair passes this clock test and fills
all space. A smooth envelope can give it unit charge and preserve
its timing, but cannot turn it into a coupled solution.

**Can a clock run in a field supplied from outside?** Yes. For
a finite C² Dirac wave in any real potential, suppose the full
matrix follows the relative clock law above and both halves of
the wave occur together somewhere. Then the signed rate difference
is exactly 2m. The squared speed must vary at frequency 4m somewhere
for m > 0. A calibrated recording can give the mass. We still
need a unit of time.

The [Loss–Yau magnetic zero mode](https://doi.org/10.1007/BF01211595)
gives an explicit normalized pair. Every mass can start with the
same wave in the same prescribed field. Its density stays fixed
while its current reverses along the field. One half alone gives
a silent clock. The pair fails Gauss's law everywhere because the
electric field is zero.

The peak axial dipole in bare magnetons is mℓ for a chosen length ℓ.
Multiplying by the field energy in units of m cancels the length
and gives the magnetic helicity 9π²/q² in the displayed gauge.
With the [Dunne–Min convention](https://arxiv.org/abs/0808.2991)
the dimensionless helicity is 9/16. At 0 < q²/(4π) ≤ 1/137,
a peak of one magneton requires more than 968 rest energies in
the supplied field alone. This oscillating dipole averages to
zero. The estimate concerns that pair and that field.

**What does going around a circle actually select?** For the
prescribed Hopf field, let g multiply the potential in place
of 3 in the Loss–Yau example. On a closed field line, two
effects change the phase. The moving spin axes contribute 3.
The magnetic potential contributes g. The wave must come back
to itself, so the difference must be an even integer. A separate
estimate excludes the last weak fields.

Lean checks both directions. A nonzero finite spatial zero mode
exists exactly at |g| = 3, 5, 7, … for q ≠ 0. At every allowed
strength there is a normalized solution of the full Dirac equation
at **every mass**. The allowed strengths and magnetic helicities
are known from the [magnetic zero-mode literature](https://arxiv.org/pdf/0808.2991#page=1).
Here the necessity proof uses ordinary three-dimensional derivatives,
finite total charge on just one slice and the closed field lines.

For arbitrary mixtures, the peak can be smaller. In current units
the absolute axial dipole times the prescribed field energy is
at most the helicity. Equality at a given instant requires the
two halves of the wave to agree everywhere up to one overall sign.
Balanced pairs reach this limit at the start for any length. None
of these fields can satisfy Gauss's law for a nonzero total charge.

**Can the whole dipole be still while the current moves?** Yes.
At g = 5 the two halves can have different spatial patterns with
exactly the same combined density as the round g = 3 example. In
one such wave the total axial dipole is zero at every time, while
the signed current divided by the local density swings from −1 to
+1 at a fixed point for positive mass.

For this family, three fixed locations act like the three coordinates
of one moving arrow. Together they determine the full current. The
arrow has unit length and turns through 2mΔt, even with unknown
complex mixing. A calibrated time until the first right angle gives
m = π/(4Δt). Three exact snapshots at 0, τ and √2 τ also determine
a nonnegative mass. At finite precision any finite schedule admits
arbitrarily fast lookalikes. An external upper bound on the mass lets
us choose a short interval and prove a sharp error bound.

The time unit comes from the observer. The strength of the prescribed
field still leaves the mass free.

**How much of that result depends on guessing a wave?** The field
and the spatial zero-mode equation narrow the possibilities. At
strength 3 + 2k every finite solution comes from two homogeneous
polynomials of degree k. The proof includes solutions with zeros.

Suppose the density is constant on the unit sphere at a single
time and the total charge is one. Then the density everywhere is
the same round profile, and only strengths of magnitude 3 and 5
work. Three gives identical signed speeds everywhere. Five forces
the three-reading clock above, even if the field is reversed.
Adding a fourth reading at (1,0,0) separates the two possibilities
at a single instant. The distance from any constant record is at
least 1/√2 in the second case. Below √2/8 error per reading the
same data cannot fit both. At that cutoff two waves of the same mass
can give identical noisy data. All positions here use the known
length of the field as one unit.

**Does the current go around the circle?** Follow a point whose
velocity is the local current divided by density. In this entire
prescribed family the point stays on one field line. For positive
mass it goes back and forth, or stands still. It cannot keep moving
at light speed on any open time interval. The earlier free packet
with a circular lightlike current has a different spatial equation.

Start when the speed equals light speed. The point travels a distance
**L = 1/(2m)** along its line before stopping, then retraces the path.
On a circle of radius 1/(2m) that is one radian, about 57 degrees.
On the straight central line it travels the same distance. On a
smaller circle it can even make several turns before reversing.
The endpoint alone can hide those turns.

So a calibrated ruler and an identified light-speed crossing give
m = 1/(2L), even if playback speed varies. The path length must be
measured in independent units. Choosing the loop size is still
external. For zero mass a normalized example follows the exact
unit light-speed circle indefinitely.

**Can a circle move at light speed even when the current crosses it?**
Imagine a row of lamps. Each one flashes when the local current
reaches light speed. Follow the flashes around a circle. At each
flash the current itself can be moving at a 45° or 135° angle to
the sequence. In the round example the total axial dipole stays
zero throughout.

For the prescribed family at positive mass the flashes can track
a horizontal circle centered on the axis. If the density is uniform
on just the unit sphere at one time, the strength must have magnitude
5 and the angular rate must be 2m. All the circles satisfy

$$(r-\sqrt{2})^2+h^2=1.$$

Here r is radius and h is height in field units. The middle slice
cuts two circles of radii √2 ± 1. A flash moving at light speed
requires 2mr = 1. With height free, **every** m from (√2−1)/2
through (√2+1)/2 works. The interval is dimensionless. In ordinary
units m here means physical mass times c times field length divided
by ℏ. The rotating pattern selects no absolute mass.

A fixed probe can read the mass near a lightlike event. If the speed
in units of c is v a time Δt later, √(1−v²)/(2|Δt|) tends to m
in natural units. A probe moving with the current at the instant of
the flash gets the same limit. A probe following the flashes keeps
seeing v = 1. In fact, for any finite mode in this family at nonzero
mass, no path with lightlike readings accumulating at an event can
follow the current even at that event.

**What if the spot is free to slide?** Imagine a bead on a
tilted hoop. Rotate the whole hoop about a vertical axis. A
painted dot on the hoop traces a horizontal circle. A sliding
bead can move faster. At slow rotation the bead can still
maintain unit speed by sliding.

For the same round family, allow **any** differentiable path
through flashes at all times. A speed limit V requires
2m ≤ (1+√2)V. Equality forces the inner equator and zero axial
dipole. Every allowed positive m has an example with speed
exactly V. So at light speed the upper endpoint survives and
the lower endpoint disappears. If we drop the density condition,
all positive masses work at every positive speed.

Two flashes also give a clock. Convert each position to its
unit vector on the Hopf sphere using the known field geometry.
The smaller angle between the two unoriented axes is
2m times the elapsed time, up to a quarter turn. The flashes
may come from different curves. For longer gaps the result can
fold back on itself. This is a mass measurement in an external
field and requires a calibrated time gap.

**Does an oval work?** Imagine moving a sensor around a tilted
oval at one frequency. Its two axes and center can be chosen
freely. In the round family at positive mass, a cluster of
flashes at a finite time already forces a circle. A horizontal
circle turns at twice the mass frequency. A pole-to-pole
circle on the unit sphere turns at the mass frequency. The
same two shapes exhaust paths of constant speed at fixed
distance from the field center.

For a circular track at light speed, setting the distance
from the **field center** to 1/(2m) leaves only the two
equators. Setting the radius from the **orbit center** to
1/(2m) allows every mass between those endpoints. The orbit
can move above or below the equator.

**How fast does the spot cross the magnetic field?** Picture
the field lines as stripes. Sliding along a stripe changes the
spot's velocity. Its speed across the stripes gives

$$|q\mathbf B|\,v_\perp^2=5m^2.$$

This local test needs a path with a velocity at the observation
time and flashes accumulating there. One snapshot can give
the same entire wave at different masses. The formula works
at any field length, with the calibrated field supplying the
scale. In units with ℏ = c = 1 the critical field is
`m²/|q|`. For a light-speed spot the local field must be at
least 5 times that strength. If its strength stays constant,
only 5 or 10 times the critical field can occur.

**Which way can a flash move?** At a flash in the round
strength-five family, imagine drawing arrows from a single
point. Their tips form a straight line parallel to the field.
They all cross the field in the same direction at the same
speed. Only the motion along the field is free. At prescribed
speed V, the tips must also lie on a sphere of radius V.
There are zero, one or two choices as |qB| V² is below, at or
above 5m². Every choice occurs on a smooth path that returns
to the same position after π/m. Its speed can change on the way.

A path following flashes continuously cannot even revisit
the same field line sooner. The return must take a whole
number of cycles. This part works without the round shell.
Two isolated readings on that line can be half a cycle apart.

**How much does a return tell us about mass?** Give each field
line its own color. Follow the flash and time how long it takes
to see the starting color again. For a differentiable track
lasting for all time, that wait T is the same wherever you start
the timer. The actual spot may be somewhere else on the line.

| Field strength parameter | Possible masses from T |
| --- | --- |
| ‖g‖ = 5 | π/T |
| ‖g‖ = 7 | π/T or 2π/T |
| ‖g‖ = 3 + 2k | nπ/T for n = 1, …, k |

Every entry is attainable. Even for a known field and one
fixed circle traversed at unit speed, every listed mass can
give the same current velocity at the spot throughout the
motion. The waves can have different numbers of turns inside
one lap. A return time is a measured clock. The model still
supplies no absolute scale.

**What if the detector also measures density?** Consider two
waves in the same prescribed field, each with one unit of total
charge. At strength magnitude seven there is a unit-speed circle
where a detector following the flash records identical density
and all three current components for masses m and 2m. The
smaller example has radius (√5 − 2)ℓ. Even covering the entire
moving field line with detectors gives the same readings.

Leave one detector at the starting point instead. A quarter
lap later it sees the current at rest for m and at light speed
for 2m. There is positive density in both cases.

More generally any two entries from a row above can match on
a suitable rotating field line. If one is the highest winding k,
exactly two tori work for each lower winding. Three different
masses including that highest one cannot match on a single such
path. The restriction here is uniform rotation of the ratio η/ξ.

A fixed detector also resolves the candidates on a general
differentiable track. Time its first field-line return T.
At the original spot, take the current speed v after a delay
δ = T/(4k) from a flash. Then m = arccos(v)/(2δ). Both this
test and the quarter-lap test use a clock supplied from outside.

**How long can the spot stay at or below light speed?**
Let ℓ be the length supplied by the prescribed field. For
positive mass, nonzero q and |g| = 5, the round family gives

| Duration of speed limit | Exactly when a track exists |
| --- | --- |
| One instant | mℓ ≤ 2 |
| A nonempty open interval | mℓ < 2 |
| All time | mℓ ≤ (1 + √2)/2 ≈ 1.2071 |

At mℓ = 2 the spot can meet the limit only at the center.
It immediately moves faster on either side of that instant.
The spot marks a pattern of the wave. The result does not
allow a particle or a signal to move faster than light.

There is a cost even when we allow the spot to slow down.
For 0 < q²/(4π) ≤ 1/137, keeping it at or below light speed
for all time takes **more than 2,228 rest energies** in the
prescribed magnetic field. The exact minimum is attained on
the inner equator. This is a test of the supplied field.
The spot does not carry the current, and we still have no
absolute electron mass prediction.

**A pulsing wave has a test of its own.** If the total momentum density returns once,
zero bare mass forces zero signed total energy. At positive bare mass m, a charged
normalized wave with such a return has absolute energy strictly below m. Even without
a return, a confined wave with absolute energy equal to m cannot keep a fixed share
of its charge moving above any fixed positive speed in the long-time average.
Lean checks these results from the coupled equations with the decay, return or
confinement conditions below. The energy identity is related to the
[relativistic virial theorem](https://arxiv.org/abs/1306.0722).

**Even a core at rest has an energy cost.** The same displacement matrices that
describe the free oscillation turn a cross term in the coupled energy estimate into
a spatial divergence. Gauss's law alone shows that keeping half the charge
on average in a moving ball of radius 1/(2m) costs at least am/4 in mean field
energy, where a = q²/(4π). The matter energy can have either sign.

With a uniform bound on the mean squared spatial Dirac action, a confined wave
with energy magnitude m > 0 and nonzero charge loses its time-averaged charge
from every fixed-radius moving ball. Even without stress confinement the
accumulated mismatch in the trace identity must grow at least logarithmically
at that energy. The proof adds the costs of successive disjoint time intervals.

**One reading and a clock.** The same weighted charge test gives a bound
even when we do not know the shape. If the initial reading is at least half,
the momentum density returns after time τ and the mean squared spatial Dirac
action is at most m², then

$$m^2 \ge E^2 + \left(\frac{q^2}{9\pi^2(k^{-1}+4\tau)}\right)^2.$$

For k = 2m, a return within one cycle of angular frequency 2m and a ≥ 1/138,
a sharper estimate puts the energy magnitude more than nine parts per million
below m under the same assumptions. The initial reading weights the whole
wave. A charge at radius 1/k contributes half its value. No continuing
localization, orbit or periodic motion is assumed.

**What would it take to stay that small?** A magnetic field can reduce
the spatial Dirac action. The field itself costs energy. Let R be the
time average of the charge's root-mean-square distance from a center
chosen separately at each time. Let Ω be the root-mean-square kinetic
time momentum, including the electric potential. For a returning wave
at a ≤ 1/137 we obtain

$$R^2(\Omega^2-m^2)>1.1966.$$

If R ≤ 1/(2m), this requires Ω > 2.405m, whatever the return time.
Even without a return, at this size Ω ≤ 2m would require total energy
above 1.94m. A current oscillating at 2m need not satisfy that bound on
Ω. The size condition concerns the whole wave. It would be a separate
physical assumption to apply it to a proposed orbit of a point charge.

At a ≤ 1/137 the initial measurement test above can also use this
magnetic estimate. With the same return deadline and action ceiling,
the half-reading forces a deficit over 0.25%. An initial rms radius at
most 1/(2m) forces over 2.3%, with no later radius restriction.

**Two sparse observations suffice.** Suppose the signed spatial moment of
the momentum change stays bounded along a sequence of times tending to infinity.
Suppose also that the mean squared spatial Dirac action stays bounded along
some sequence of times tending to infinity. The two sequences can be different.
Then the energy magnitude is strictly below m. These are necessary conditions
on a normalized classical wave under the regularity assumptions below.

For the stationary states specified below at
electron coupling, any ball of radius 1/(2m) contains at most five billionths of
the charge. At mean angular projection of magnitude at most 1/2, the largest
allowed upward shift of the current moment is less than 1/43 of the observed
electron excess. Lean checks the rescaling directly and the stationary estimates
from named integral hypotheses. The paper gives the analytic steps leading to them.

**Which way does the moment move?** On the weak, spin-up branch through the
positive radial Choquard profile, the quadratic shift cancels. The next term
is strictly negative in bare-mass units. Doubling a sufficiently small coupling
therefore produces about sixteen times the deficit. Lean checks the sign from
the radial response equations and the moment inputs below. The paper derives
those inputs. We have no certified interval reaching the electron coupling.

## The verdict in brief

* **Where the free equation comes from.** [FreeDirac.lean](Zitter/FreeDirac.lean) derives the
  massive free Dirac equation independently of spacetime algebra. Start with a first-order
  wave equation and require a complete set of energy modes on the relativistic mass shell.
  The Clifford relations follow, and four complex components are the minimum.
* **Equivalence.** The spacetime-algebra Dirac equation is the matrix Dirac equation, with and
  without a potential. In the parts formalized here, no mathematical error was found in Hestenes'
  formalism.
* **What the Dirac equation gives.** For free plane waves the frame turns at `2m/ħ` in every
  inertial frame (P2, P3). Hestenes' rotor equation in a field (P4) is the semiclassical, first
  order in `ħ`, limit of the Dirac equation, with `g = 2`, along the flow and in a gauge with
  `eA·v = 0`. The phase frequency itself depends on the gauge.
* **What is added.** The point charge (P1) and its orbital spin (P5) are not consequences of the
  Dirac equation, and they meet a dilemma. If fields act at the charge, every orbit has `g = 1`
  and the charge's circle gives a third of the Darwin term. If they act at the centroid, as P4
  assumes, the zitter phase drops out of the dynamics. A light-speed point charge also radiates
  without bound, and a compactly supported, periodic, free Maxwell field is zero (Laue).
* **Experiment.** Under P4 the zitter phase drops out of the dynamics
  (`zitter_phase_decouples`), so P4 gives no resonance at the zitter frequency. The
  special-relativistic kinematics of resonance searches, at de Broglie's and at the zitter
  frequency, is proved independently of the model.

## Postulates and inputs

| | Statement | Status |
| --- | --- | --- |
| **Free equation** | At one fixed `m ≠ 0`, use a nonzero finite-dimensional complex amplitude space and a constant-coefficient Hamiltonian affine in momentum. At every momentum the energy modes with `E² = m² + ∑ pᵢ²` span this space. Use `E ↦ iħ∂₀`, `pᵢ ↦ −iħ∂ᵢ`. | Inputs to `derive_free_dirac`. Special relativity supplies the dispersion law. The wave ansatz, completeness and quantum substitution are additional assumptions. |
| **QED vertex** | Free modes as above, positive mass, nonzero dimension, on-shell external legs with spacelike transfer. Use the Feynman-gauge one-loop rule, external spin sums, charge squared 4πα, common +iε, real energy first, a positive vector mass and one Pauli–Villars subtraction. See [the integral](Zitter/CausalIntegral.lean). | Physical inputs. The magnetic projector, contour, convergence and limit are checked. Take ε to zero at fixed masses before the joint static, photon-mass and ultraviolet limit. |
| **Spin interpretation** | Standard four-component matrices, momenta ±b along x with b > 0, the usual identification of the static transverse response with g/2 and unit charge at zero transfer. | Lean builds the two normalized positive-energy columns. For arbitrary matrices the mean transverse response and charge reproduce the complex projector. Either spin direction works in the regulated integral. The spin and charge terms are combined before integration. |
| **One polarization insertion** | Four-component Dirac field with unit charge magnitude, positive internal mass. The inputs to [the nested calculation](Zitter/DressedMoment.lean) are the Euclidean fermion loop with a second mass difference, zero-momentum charge subtraction, analytic continuation of the scalar photon line, and insertion into the Feynman-gauge vertex with one translated ultraviolet subtraction. | The inner regulator goes first. The causal boundary value follows both outer integrations, then the static limit and ultraviolet removal are joint. Lean derives the spectral representation including both interchanges. No simultaneous unregulated eight-dimensional integration is asserted. |
| **Independent insertion checks** | The two-body calculation uses single-particle measures, optical normalization and transverse projection. The [two reduced prescriptions](Zitter/BubbleInsertion.lean) separately use the dispersive insertion and the spacelike static folding rule. | The spin trace, integrated phase space, cut density, complex logarithm jump and charge-subtracted scalar agree. The nested proof provides a derivation of the spectral insertion in this model. |
| **Spectra** | For the optimal single reading, vector components have nonnegative squared mass, positive weights and finite integrated response. For the leading hadronic term take the standard once-subtracted dispersion formula, with positive measure and three inverse moments. | The magnetic kernel and inequalities are checked. The sharp interval uses positivity alone. A signed difference of two spectra need not satisfy the single-reading bound. |
| **One versus three moments** | For this comparison alone set the squared mass cutoff in both classes to 4mπ², as in [Charles et al., Eqs. 2.2–2.3](https://inspirehep.net/files/784b79df1351daeb300517c56972edc0#page=2). Allow any positive measure above or at the cutoff, including atoms. | One class uses just the first interval, the other uses all three. The cutoff is a benchmark assumption. The [π⁰γ channel](https://arxiv.org/pdf/1802.02995#page=26) can extend below it. |
| **Magnetic benchmarks** | Use [CODATA 2022](https://physics.nist.gov/cuu/Constants/Table/allascii.txt) electron mass and mass ratios, [Morel et al.](https://doi.org/10.1038/s41586-020-2964-7) inverse coupling, [PDG 2024](https://pdg.lbl.gov/2024/listings/rpp2024-list-pi-plus-minus.pdf) charged pion mass and [Charles et al., Table II](https://inspirehep.net/files/784b79df1351daeb300517c56972edc0#page=15) KNT moments. Compare with [Fan et al.](https://doi.org/10.1103/PhysRevLett.130.071801). | External data as decimal intervals. The hadronic test fixes masses and coupling. Its independent one-error box ignores correlations and has no assigned coverage probability. The classical comparison retains all the stationary balance and moment hypotheses below. |
| **Repeated insertions** | For a finite list of unit-charge Dirac species take 0 < dᵢ = (mₑ/Mᵢ)² ≤ 1. Use the same subtracted Euclidean tensor per link, photon contractions in series, a common inner regulator and analytic continuation of the projected line. Insert it in the regulated outer magnetic vertex as above. | Defined in [ChainTensor](Zitter/ChainTensor.lean), [ChainPhoton](Zitter/ChainPhoton.lean) and [ChainReading](Zitter/ChainReading.lean). The tensor powers, signed spectrum, interchanges and either spin reading follow. No infinite diagram expansion is assumed. |
| **Graph scope** | Connected trivalent electron vertex, one external photon, proper under deletion of an internal edge. When applying charge reversal, pair triangle orientations with reversed loop routing and identical scalar weights. | A separate graph theorem characterizes the maximal number of closed fermion lines in the absence of triangles. The trace identity cancels matched pairs. Symmetry factors and counterterms for the complete theory remain outside this model. |
| **Chain benchmarks** | Use 137.035 ≤ 1/α ≤ 137.037, 0.00483633159 ≤ mₑ/mμ ≤ 0.00483633181 and 0.000287566 ≤ mₑ/mτ ≤ 0.000287604. The cutoff test truncates the variable t = −log(1−r) at 24 ≤ T ≤ 400. | Ranges enclose the magnetic benchmarks above. Only the cutoff result uses T. The cancellation classification holds for any α > 0 throughout the mass windows. |
| **Numerical conditioning** | For a fixed order m a linear weight must preserve the answer for every integrable signed density supported on [0,1/4] whose moments of degrees 0 to m−2 vanish. The error model allows a pointwise relative perturbation of the final integrand. | [Exactness](Zitter/ChainUniversal.lean) and [static optimality](Zitter/ChainStaticBest.lean) are mathematical statements. They do not control errors in the mass inputs, root finding or quadrature. |
| **Noisy spectra** | The unknown integrable signed density is supported on [0,1/4] and has n exact zero moments starting at degree zero. Its observation has additive error bounded by a fixed integrable envelope, nonzero on a set of positive measure and zero from 1/4 on. The next moment has absolute error at most τ ≥ 0. | [Recovery](Zitter/ChainRecovery.lean) permits every estimator. The model is deterministic and independent of the relative errors above. |
| **P1** | The charge is a point with velocity `u = e₀ + e₂`, `e_μ = Rγ_μR̃` | Assumed. Needs a no-radiation postulate as well (`circlePower_tendsto`) |
| **P2** | In the rest frame of the mean motion, `R(τ) = exp(−iσ₃ωτ/2)` | From Dirac for free plane waves (`movingWave_frame`); gauge dependent (`zitter_gauged_away`) |
| **P3** | `ω = 2m/ħ` | From Dirac for free plane waves (`movingWave_zitter`); gauge-invariantly as the covariant frequency |
| **P4** | In a field `F`, `Ṙ = (e/2m) F R − (ω/2) R iσ₃` | Assumed; it is the first-order WKB limit of Dirac in the gauge `eA·v = 0` (`semiclassical_P4`), not an exact consequence (`planeWave_P4_iff`, `mixedWave_not_P4`) |
| **P5** | The spin is the orbital angular momentum `m r ∧ ṙ` of the charge | Assumed; not Tetrode's (`tetrode_rest`); the spin is the orbital angular momentum of the Belinfante flow `½∇×s` (`belinfante_angular_momentum`) |
| *Inputs* | Minimal coupling `∇ψ iσ₃ħ − eAψ = mψγ₀`; the vacuum Maxwell equations; Liénard's radiated power; the classical moment `(e/2) r ∧ ṙ` of a point charge and `½∫x × j` of a current; Dirac's Darwin coefficient `ħ²/8m²` | Standard physics, taken as definitions or hypotheses and named where used |
| **Correlations** | Free Heisenberg evolution with velocity α, positive rest spin mixture of polarization −1 ≤ s ≤ 1, full operators inside the two-time product. Breit spinors have unit Euclidean norm. | Definitions for comparing the rest rotation, operator moments and transition amplitudes. No field response assumed. |
| **Wave bilinears** | Commuting complex amplitudes, current ψ†(1,α)ψ and real canonical tensor Re ψ†(1,α)iħ∂νψ. The helix uses coherent modes at ±k with matched weights and a specified polarization. | The particular pair is a construction. The general tensor identity requires only that both modes at ±k solve the same free matrix equation with ħ ≠ 0. |
| **Positive-energy packet** | Free modes of mass m > 0 in ħ = c = 1 units. Angular weights a + b n_z², ring radius R > 0, energy cutoff with pR ≥ 2 and weight u exp(−u) at excess energy u in units of the chosen spectral scale. | The angular reduction of the three-dimensional packet is the starting point of the Lean trace calculation. |
| **Probability estimates** | Normalized position and momentum laws, finite mean energy and the scalar Plancherel identity. For tube residence use a temporal Fourier estimate below the spectral split and spatial norm conservation above it. | Explicit hypotheses in Lean, with the Fourier arguments in the companion draft. |
| **Classical comparisons** | Same-sign normalized charge, bounded speed, integrable moments and Fourier components. Spin projection 1/2 and isotropic potential averaging for the static test. The trial ring has energy 1/(2R) + κR for R > 0 and neutral, spinless support. | Conditional models in ħ = c = 1. The frequency test requires the same distribution and velocity for both transfers. |
| **Maxwell–Dirac** | One classical commuting spinor, minimal coupling, sourced Lorenz-gauge Maxwell equations □A = qj, no external field or fixed boundary scale. Normalization means ∫ψ†ψ = 1 on every slice. | The dilation uses the full time-dependent equations at fixed ħ and q. Energy and stationary tests use rationalized units ħ = c = 1 and a = q²/(4π). |
| **Scale tests** | Compare corresponding times in one frame with a common origin. Use finite slice integrals for the observed moments. The energy scale uses the regularity and decay below, nonzero absolute energy and fixed ratio of bare mass to absolute energy. | The separate calibration test prescribes k in external inverse length units and a weighted charge at time zero. It assumes a given normalized shape. No such measurement is assumed in the field equations. |
| **Positronium spectroscopy** | Bound-state QED inputs in [the calibration note](paper/ruler.pdf#page=2). With F = mₑc²/h and a = α, take f = (3/16)Fa²U, g = (7/12)Fa⁴V, d = 4(π²−9)Fa⁶W/9. The first two are optical and hyperfine intervals in cycles per second. The last is the triplet decay rate. | Leading order sets U,V,W to 1. The first corrected inverse takes U = 1, V = 1 − ka, k > 0 and 0 < 3ka ≤ 2. QED coefficients, published readings and experimental corrections are external. The numerical second-order calculation is separate. |
| **Product direction** | In ℏ = c = 1 units use even amplitudes, fifth generator left I, horizontal derivative ∂μ − κ Aμ ∂y, bulk mass M, one Fourier wave and an optional phase boundary over 2πR with R > 0. | `ProductDirac` is a separate choice. The full spin connection on a bundle can add field-strength couplings. |
| **Geometric charge** | Unwarped Einstein reduction, one canonical Maxwell term, mean squared Killing length 16πG, q² = 4πα, G > 0. Flat charge is the momentum pairing with the generator. Curved charge uses the spin lift of an isometric circle. Four-dimensional m² = M² + d² for internal eigenvalue d. | [Kaluza–Klein normalization](https://arxiv.org/pdf/gr-qc/9805018#page=22). No gauge mixing, flux or extra kinetic terms. Use the laboratory coupling as a fixed input in comparisons, α ≥ 1/138 and 1/(Gm²) ≥ 560 × 10⁴² for the electron. |
| **Curved spinor** | Closed connected Riemannian spin space with unit total volume measure, normalized untwisted Dirac eigenspinor, [Kosmann derivative](https://arxiv.org/abs/2506.09126), real Green identity, integrated Lichnerowicz formula and Poincaré inequality on invariant functions. | Geometric identities and regularity as detailed in [Sections 3–5](paper/geometry.pdf#page=3). The concentration and neutral gap tests take nonnegative spinor-weighted scalar curvature. The general inequality keeps its sign. |
| **Heat and scalar modes** | Nonnegative Ricci curvature, scalar heat domination, mean preservation, [Li–Yau](https://doi.org/10.1007/BF02399203) comparison, Bishop–Gromov volume comparison, orbit averages of distance tents and the scalar min–max principle. | Lean checks the consequences of these analytic inputs. The six-dimensional test concerns the positive invariant scalar spectrum, without assigning it a particle content. |
| **Momentum levels** | One family per momentum, mass a norm on a translated lattice, optionally with a common bulk coordinate or fixed linear charge. Count multiplicities before any projection. | Third-level bound needs reflection through the electron. Integer-line counts use 206–207 and 3470–3480 for the two heavier masses in electron units. |
| **Tau comparison** | [Tree V−A decay](https://arxiv.org/pdf/1310.7922#page=4), equal weak couplings, massless neutrinos, no finite-W or radiative correction. Compare reflection, equal log gaps and empirical Koide. R = 206.7682827 from the muon-to-electron ratio. | The Lean bounds start at the phase-space density and use R ≥ 200 or 206.76 ≤ R ≤ 206.77. [Belle II Eq. (6.1)](https://arxiv.org/pdf/2405.14625#page=17) supplies the separate retrospective test. |
| **Ladder gap** | Euclidean Landau-gauge quenched rainbow truncation, [Roberts and Williams, Eqs. (4.5)–(4.6)](https://arxiv.org/pdf/hep-ph/9403224#page=45). In ℏ = c = 1 units use x = p², L = Λ² > 0, real continuous M,P on [0,L], P(0) = 0, P(L) + LM(L) = LB, M′ = P/x², P′ = −axM/(x+M²) in the interior. For a constant gauge interaction a = 3α/(4π). | `LadderGap` is a separate model. The response theorem can also use a prescribed local a(x). Positive branch means M > 0 on [0,L]. No vacuum stability or identification with a pole mass is proved. |
| **Hierarchy tests** | At B = 0 the Euclidean crossing M(u)² = u is compared with a measured squared mass. Use one unreduced Planck cutoff, L/uₑ in [560,580] × 10⁴² and log(L/u) in [92.38,92.41] for muon and [86.73,86.76] for tau. Inverse lab α in [137.035999,137.03601]. | [External inputs](paper/gap.pdf#page=8). Optional integer multipliers, common strength unit or fundamental SU(N) with F Dirac flavors and frozen [two-loop fixed point](https://arxiv.org/abs/hep-ph/9806472), D = (13N²−3)F−34N³ > 0, 4aD = 6(N²−1)(11N−2F). |
| **Screened gap** | [Radial max kernel](paper/screening.pdf#page=2), Landau gauge, bare vertex, unit wave function factor, one active species, zero source. In units of the reference mass use L = exp T ≥ 1, a = 9/(4W), W = 3π/α_eff ≥ 1, W ≥ 50 for x ≤ 1. Continuous W with H = −xW′ in [0,1] except for a possible kink at x = 1, 1−H ≤ 6/x for x > 1. Positive continuous M with M(0) ≥ 1 ≥ M(1). | Truncation and normalization are external. For the separate linear test use the [1992 equation and boundaries](https://doi.org/10.1143/ptp/88.4.737), c = 9/(4N_f), 1 < l < r. [Kummer basis identities](https://dlmf.nist.gov/13) are external. |
| **Screening profiles** | W = s − log(1+x) or s − Φ(x), where Φ = 6∫₀¹ v log(1+xv) dy, v = y(1−y), using the [one-loop polarization](https://www.slac.stanford.edu/pubs/slacpubs/14250/slac-pub-14479.pdf#page=2) with constant loop mass equal to the reference mass. For existence take s ≥ 107 and M(0) = 1. | General shooting conditions in [Section 7](paper/screening.pdf#page=7). Log bare convention 3π/(s−T). For the lepton test take s = 3π/(n α_lab), the hierarchy inputs above with Tₑ in [103,103.08], and identify the reference scale with the measured mass. Also test W(L) = s−T. This identification is independent of the equation. |
| **Screened scaling** | Use the screened gap above along positive branches with T → ∞. Define η = d/W(exp T) − 1 for the limiting inverse coupling d. For the linear comparison take c = 9/4, l ≥ 4.5, r = l+T, B > 0 with the displayed derivatives at both endpoints, B′(r) = 0 and zero source at l. | [Equal log interval](paper/screening.pdf#page=11) is the comparison convention. For the forward expansion use s → ∞, fixed σ and 0 ≤ s+σ−T−W(exp T) ≤ 6 exp(−T). The two smooth laws satisfy this with σ = 0 and 5/3. The low-momentum boundary data differ between linear and nonlinear comparisons. Existence of long branches, the coefficient and the logarithmic power are proved. The mass is a reference scale. A pole interpretation would require extra physics. |
| **Regulated differential equation** | [Roberts and Williams](https://arxiv.org/pdf/hep-ph/9403224#page=47), Eqs. (4.14)–(4.16), one species, μ = B(0) = 1 in mass units, s ≥ 107, T ≥ 0, s−T ≥ 2. B continuous and positive on the closed interval, twice differentiable inside. The weighted derivative x²B′ extends continuously to zero at the origin and has a continuous left trace at the cutoff. Zero ultraviolet source. | [Precise equation and comparison](paper/screening.pdf#page=16). The bare parameter is α = 3π/(s−T). Δ = α − 3π/d. The result concerns the mass function of this kernel. The full system with a dynamical photon is outside the assumptions. |
| **Contact term** | In the [gauged NJL normalization](https://arxiv.org/abs/hep-ph/9212208) use a = b(1−b), (a+g)r = a and P(L) = −rLM(L). No elementary source. | B now records the contact contribution. Take b in [1/600,1/500] and u/L in [1,2] × 10⁻⁴⁵ for the sensitivity test. |
| **Lepton mass patterns** | Positive ordered square roots of charged-lepton masses. Koide's condition makes three times their squared norm twice the square of their sum. A fixed phase of 2/9 radians is an additional hypothesis. Use R = mμ/mₑ and a calibrated tau rest energy for the conditional ruler. | No running-mass theory. The [measured ratio](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=46) supplies electron information. The [tabulated muon mass](https://pdg.lbl.gov/2026/listings/rpp2026-list-muon.pdf#page=1) already uses it. |
| **Symmetric potential tests** | Real permutation-invariant polynomials in three variables. Require a strict local minimum at a positive ordered triple along fixed sum and pair sum. For integer tests restrict to homogeneous sextics in the ordinary monomial basis, with a common positive factor allowed. Normalize the first entry to 1. | R in [206.76825, 206.76831] or [206.7682781, 206.7682873]. Either Koide exactly or √(mτ/mₑ) in [58.9676, 58.9708]. The second bracket uses the reference mass. These are chosen tests of a model, with no assumption of a fundamental scalar potential. |
| **Time-dependent energy** | C² spinor and potential. The total tensor adds the real gauge-covariant canonical matter tensor to the Maxwell tensor. Components are C¹, spatially integrable with first spatial derivatives, and integrable with time derivatives on every finite forward slab. | `Decaying` permits Coulomb tails. The local conservation and trace laws are proved. Total energy is signed and need not be pointwise positive. |
| **Return** | Total momentum density T⁰ⁱ at each point agrees at times 0 and τ > 0. | No harmonic time dependence or coupling bound. Normalization is used for the speed and strict energy bounds. The latter needs m > 0 and q ≠ 0. |
| **Confinement without return** | Uniformly bounded L¹ change in momentum density and time-averaged L¹ diagonal stresses. For every c > 0 the mean absolute diagonal stress outside the cube of half-width cτ tends to zero with increasing duration τ. | A fixed integrable spatial envelope suffices. A moving pulse with compact support at each instant fails this test. The vanishing fast-charge conclusion additionally identifies the magnitude of the signed energy with the positive bare mass. |
| **Moving charge** | Measurable space-time region inside a ball of radius R on every slice, with arbitrary centers. Use a normalized wave for time averages and finite field energy on the slab. | The Gauss estimate uses a same-sign portion of charge, with no symmetry or support assumption on the rest. The radius 1/(2m) is a chosen test scale. |
| **Spatial action** | The squared Euclidean column norm of Hₛψ = −∑ᵢ αⁱpᵢψ is integrable on the slabs considered. The uniform bound means its integral is at most L times the duration for fixed finite L > 0. | pᵢ is the covariant momentum. This is extra regularity. The weighted growth estimate needs only integrability on finite slabs. The logarithmic growth and moving-ball limit use the uniform bound. The half-charge and single-reading comparisons explicitly impose a mean at most m². |
| **Rate tests** | A fixed kinetic rate in each rest projection means p₀ψ = cψ + dβψ with real constants c,d locally about every point of one normalized slice. Use the C² Dirac and Maxwell inputs with q ≠ 0. | An excluded time law, with no energy, stress decay, duration or size assumption. The strict kinetic bound on a slab also takes finite action. The statements in terms of energy use the time-dependent stress hypotheses. |
| **Inverse mass measurements** | The calibrated pairing uses the time derivative and scalar potential in fixed units, ħ = 1, known coupling, unit charge and finite spatial action over positive time. The aggregate measurements are the signed energy, mean field energy, rms kinetic time momentum and, without a return, mean scalar. | Exact pairing uses only the Dirac equation. The strict intervals and signed rate comparison use the coupled inputs, q ≠ 0 and the indicated return where required. The interval tests are necessary conditions. |
| **Relative rate test** | For C² coupled fields, q ≠ 0 and any real mass, test p₀ψ = cψ + dβψ at all spatial points on an open time interval of positive length. Only d ≠ 0 is constant. A real c can be chosen separately at each event. | Integrable density on any one slice, including an endpoint, forces the wave to vanish on the whole slab. A nonzero finite charge integral excludes the law. No stress decay, recurrence, frequency spectrum, finite field energy or spatial moment is required. The optional energy comparison uses the usual stress and return inputs. |
| **Local inverse problem** | A commuting spinor solves the minimally coupled matrix equation in calibrated units ℏ = c = 1. Use the unnormalized density matrix and its four coordinate derivatives. The target potentials are unrestricted real functions and the target charge is nonzero. | No Maxwell condition. The formula is valid on data from solutions. If a competing potential needs to be smooth, the construction preserves regularity off the nodes, with no general claim across them. Comparing identical complex waves is a separate test. |
| **Local self-field data** | In ℏ = c = 1 take a C² commuting solution of the real minimally coupled Dirac equation. Use σ = ψ†βψ ≠ 0, a nonzero component on the patch and D = ψψ† in calibrated coordinates. The field measurement uses a differentiable prescribed potential. For the sourced test impose Lorenz gauge and □A = qj with a C² potential and no external source. Check the indicated coefficient or determinant before division. |
| **Stationary current inverse problem** | Use the C² coupled equations above in ℏ = c = 1. The reference solution has q ≠ 0, an everywhere-positive, integrable number density on a slice and time-independent four-current on spacetime. The compared solution is C² and coupled. It may have any real charge. | Observe D on open spacetime neighborhoods in calibrated coordinates. To infer q² as well, require σ ≠ 0 somewhere. In the calibration test compare D′(x) = g D(rx), with common g,r > 0. No spatial symmetry, boundary values, stationarity of D or finite field energy required. |
| **Axial measurements** | A C¹ commuting column solves the minimally coupled Dirac equation in a real potential with ℏ = c = 1. L is the axial current, ζ twice the imaginary part of the upper-lower overlap. Use calibrated windows. A local reading requires ζ ≠ 0 somewhere. The error estimate assumes absolute error bars and a measured denominator clear of zero. | A snapshot requires ∂ₜL⁰ = 0 on the slice. Global balances use integrable ρ and, for movies of finite positive duration, integrable endpoint difference ΔL⁰. Net spin guarantees the movie reading at ΔL⁰ = 0. Dipoles require the signed first moment to be integrable. |
| **Spin and thickness** | Same snapshot or a movie with ΔL⁰ = 0. Nonzero m, finite positive integrated number and finite second moment along one axis about any fixed center. Sharpness at m = 1/2 and q = 1 allows the continuous prescribed potential to vary with the target s and accuracy. | Only the additional energy inequality uses the normalized C² coupled solution, stress decay and total momentum return above. Its sine version retains ΔL⁰. No postulated spin orbit or gyromagnetic ratio. |
| **Full polarization** | C² commuting wave and real potential, ℏ = c = 1, minimally coupled Dirac equation with m,q ≠ 0. For the strict bound add Maxwell with this wave as source and a positive finite integral of ρ over a time slab. Take z as spin axis. | No return, moment, stress or endpoint condition. The static examples let the wave extend over each transverse plane, Ψ = (f,0,ig,0) with real f,g depending on z, scalar potential only, m > 0 and nonzero initial density. A length reading allows constant positive gain and requires calibrated distances. |
| **Stationary sheets** | Use the same minimal coupling and Maxwell source with q ≠ 0, a wave (f,0,0,ig) and potential (A⁰,0,A²,0) depending only on x¹, f and g real. For scalar recovery take m > 0, nonzero upper amplitude, zero lower amplitude and zero field strength at the center. Require nonzero density slope or vanishing second derivative. Examples choose calibrated initial values. No finite number or field energy assumption. |
| **Static inverse examples** | Take a real lower-to-upper amplitude ratio r in the time-independent Loss–Yau pair at unit field length. The charge parameter q is nonzero. | Normalization is proved. One optional measurement uses the central magnetic field. The finite-energy test assumes integrability of the field energy density on one slice. The constant-coefficient examples fail Gauss's law. |
| **Clock in a prescribed field** | Use the minimally coupled matrix Dirac equation with a real four-potential and a C² spinor. Assume integrable density on any one slice of the closed interval, a rigid nonzero relative rate on the open slab and both β sectors present together at least once there. | Then d = m. The equivalent full density-matrix test requires a nonzero commutator somewhere. Neither Maxwell's equation nor a value of the potential is needed to use this test. No single spectral peak implies this law. |
| **Prescribed magnetic example** | Use the explicit Loss–Yau potential, q ≠ 0, zero scalar potential and equal amplitudes of its two rest sectors. At scale ℓ > 0 the current dipole is q/2 times the axial integral of x × j. Use E_B = ∫ B²/2 and H = ∫ A·B in the displayed gauge. | These are definitions for a classical comparison. Lean checks Dirac, the curl, the integrals and the failure of Gauss. The weak-coupling example uses m > 0 and q²/(4π) ≤ 1/137. No identification with the measured static moment. |
| **Prescribed Hopf family** | In units with c = ħ = 1 use A⁰ = 0 and q𝐀 = gN/R² at unit length, with R = 1 + ‖x‖² and N as in the companion paper. For necessity assume a C² four-component column, zero spatial Dirac action on one slice and nonzero finite charge integral there. | The potential is defined explicitly, including the totalized q = 0 case. No time equation, spin alignment, decay rate or angular ansatz is assumed for necessity. The sharp dipole test adds Dirac and unit normalization. Use the same moment and field conventions as above. |
| **Linear Hopf pairs and sampling** | For g = 5 take the two mass phases times independent linear forms in the sphere coordinates, with unitary coefficients for the round density. Read j·n/ρ at the center and at offsets (√2−1)ℓ along the first and second axes, using the known field length ℓ > 0. | The exact three-time test uses externally calibrated times 0, u, v with u ≠ 0 and v/u irrational, and nonnegative mass. Approximate aliases use any fixed finite list of times and any positive tolerance on signed speeds. The stability bound assumes a known positive gap τ and both candidate masses in [0, π/(2τ)]. |
| **Round density test** | Use the prescribed Hopf family at unit length. On a fixed time slice require finite nonzero charge and constant density on the entire sphere of radius one about the field center. | For the current test impose the full Dirac equation and zero spatial action at all times, with unit charge on the test slice. Project onto n = N/R for either sign of g. Add a fourth position (1,0,0) to the three above. The sphere condition is a separate input to this test. |
| **Prescribed current curves** | Take a C² Dirac wave in the prescribed Hopf family at unit length, with zero spatial action everywhere and finite nonzero charge on one slice. At positive density define a curve by dx/dt = j/ρ in coordinate time. This definition carries no particle postulate. | A length reading uses known spatial units and an identified lightlike event. Count the full trace to the first spatial stop, including repeated laps. A change of parameter has continuous positive derivative. Endpoint inversion off the axis assumes at most half a turn before the stop. Matching the loop radius to 1/(2m) is an additional test. |
| **Prescribed rotating patterns** | Use the prescribed current-curve inputs. A lightlike reading has positive density and zero current square. Test a path off the axis whose Hopf ratio is a constant times exp(−iωt), with m and ω positive. Necessity uses readings accumulating at a finite time. The converse for a specified pair excludes nodes along the path. | Roundness requires constant density on one unit sphere at one time. Horizontal circles are centered on the field axis. The optional constraint rω = 1 fixes the speed of the label. No transport law is imposed on that label. The local speed limit instead uses positive density, a lightlike event and a tangent along the field in coordinate time. |
| **Prescribed flash paths** | Use the prescribed current-curve inputs. A track is differentiable for all real times with time component t and a lightlike reading everywhere. The speed cap uses the Euclidean spatial norm in this field frame. The round case needs constant density on one unit sphere at one time. | No prescribed shape, speed or tangency is part of the track definition. The spectrum tests a separate constant speed at positive m. The two-position clock uses magnitude 5, unit charge, known field geometry, identified lightlike events and a calibrated positive gap with phase advance at most π/2. |
| **Magnetic crossing and orbit tests** | Use the prescribed flash paths with a round shell and m > 0. The local test only needs a path differentiable at the limit of a sequence of distinct flash times. Use the spatial curl of the supplied potential and the path velocity in the field frame. In scaled results the round shell has radius ℓ = 1/r. | Constant speed, constant magnitude of the field, a single harmonic, antipodal points and the choice of center for the radius are separate tests. Unit-length spectra use m in field units. Measuring an absolute mass requires calibrated qB. The energy bound integrates the supplied magnetic field over space and assumes a speed cap at all times. Its numerical form uses q²/(4π) ≤ 1/137. |
| **Flash velocities and returns** | Use the prescribed Hopf zero modes with nonzero finite charge and arbitrary length ℓ > 0, m > 0. The time between visits to a fibre uses a continuous path through positive-density null readings with time coordinate t. No roundness for this test. | The velocity and speed thresholds also require density constant on one shell of radius ℓ at one time. Initial velocities use differentiability at one accumulation time. Repeating tracks are analytic with spatial period π/m. The construction imposes no speed cap elsewhere. The window test bounds speed on a neighborhood and the all-time test on the whole real line. |
| **First field-line period** | Same prescribed Hopf zero modes with m > 0, positive length, finite nonzero charge and a differentiable path through flashes at every real time. | No shell or speed constraint. Labels identify points on the same field line. The sharp examples take q ≠ 0, k ≥ 1, T > 0 and V > 0, with one unit of total number charge per wave. |
| **Matched detectors** | Same prescribed Hopf field. Each compared wave is C², solves Dirac with zero spatial action and has unit number charge. The two masses are distinct and positive. No uniform density assumed on a sphere. | For the matching classification use unit length and the rotating ratio η/ξ = z exp(−iωt), ω > 0. Compare simultaneous nonzero null readings, including density. The explicit double-mass example is also dilated to arbitrary length. The delayed speed test uses the first field-line period assumptions above, no prescribed ratio and one fixed spatial probe. |
| **Magnetic uncertainty** | Unit charge, real minimally coupled potential of class C¹, C² spinor, finite electromagnetic energy and squared spatial Dirac action on the slice or slab. The radius version requires an integrable spatial second moment on the relevant slices. | R bounds the time average of the slice rms radii, using any integrable upper envelope with a center on almost every slice. No equation of motion for the centers. The smooth detector version requires no spatial moment. |
| **Kinetic time momentum** | Ω² is the mean of the squared norm of p₀ψ on the slab. The time-dependent Dirac equation makes finiteness equivalent to finite mean squared spatial action. Return tests use the time-dependent energy inputs, positive m and return of T⁰ⁱ. | The numerical tests take a ≤ 1/137. The comparisons at R ≤ 1/(2m) separately test return, Ω ≤ 2m or mean squared spatial action ≤ m². The one-instant comparisons assume return by π/m, mean squared action ≤ m² and either U₀(2m) ≥ 1/2 or initial rms radius ≤ 1/(2m). None of these rate or size assumptions follows from a beat frequency. |
| **Initial reading and elapsed time** | For the mass bound take a normalized wave, m > 0, initial weighted reading at least 1/2 at k > 0, momentum-density return after τ > 0 and mean squared spatial action at most m² on that interval. The nine ppm test also prescribes k = 2m, mτ ≤ π and a ≥ 1/138. | These are comparison inputs. The general finite-time estimate requires only integrable action up to τ. Its linear form uses a bound L ≥ 0 on the separate averages over (t,4t] for t = r,4r,…,4ⁿ⁻¹r, with 0 < r and 4ⁿr ≤ τ. It can use the signed virial change in place of a return. |
| **Signed virial change** | At test times xᵢ times the change of total momentum density T⁰ⁱ from its initial value is integrable for each i. The magnitude of the sum of these integrals divided by log(time / reference time) tends to zero on a sequence going to infinity, with a uniform action bound. | With the sum itself bounded along such a sequence, it suffices to have a bounded action average along another sequence or an average at most L(n+1)² at times 4ⁿ⁺¹r for fixed r,L > 0. Each version uses m > 0, nonzero charge, normalization, the time-dependent energy inputs and finite action on finite slabs. No recurrence or separate stress-tail condition. |
| **Stationary states** | Phase exp(−iωt), smooth rapidly decreasing spatial spinor and derivatives, static potentials regular and zero at infinity, repulsive electric sign. Energy includes half the interaction expectation. | Real Hilbert-space equation, anticommutation, positive gradient norm, symmetric differentiable dilation tests, Coulomb representation, weak Poisson and integration-by-parts identities. The paper derives these inputs. |
| **Localization** | Normalized probability law, logarithmic derivative of √ρ off the nodes with squared mean norm bounded by the gradient energy. Radial divergence tests at every centre, Hardy estimate and decaying Dirac Green representation in the mass gap. | The last two inputs are used for the pointwise ceiling. The radius and speed estimates need fewer hypotheses. |
| **Magnetic moment** | Static current dipole q∫x × j/2, magneton mass m or magnitude of the signed total energy. Mean canonical angular projection of magnitude ≤ 1/2. The stronger energy bound assumes a definite projection ±1/2. | Symmetry of the Hamiltonian, angular and pair integrals. The definite case uses axial compression and a weighted Gordon test. Comparison to a measured spin moment is an extra identification. |
| **Weak branch and data** | Normalized radial Choquard leading profile with spin up, Pauli upper component and controlled remainders. The numerical test uses the [2022 CODATA coupling](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf). The comparison uses [Fan et al.](https://doi.org/10.1103/PhysRevLett.130.071801) | The expansion, experimental values and numerical solver are separate from the exact inequalities. |
| **Fourth-order response** | Fixed axial projection +1/2, positive regular radial seed, first-order harmonic equations in τ = 1 − (ω/m)², vanishing Wronskians and boundary terms, integrable projected densities. The moment identity and the projected right derivatives of the observables link these equations to the magnetic moment. | The written continuation and projection use the small-wave construction of [Comech and Stuart](https://arxiv.org/abs/1210.7261) and the kernel theorem of [Lenzmann](https://arxiv.org/abs/0801.3976). Lean starts at these explicit radial and observable inputs. No sign of a response coefficient is assumed. |

## Status of the main results

Kinds: **Equivalence** and **Theorem** use no physical assumption; **Dirac** is proved from the
Dirac–Hestenes equation; **Conditional** rests on the postulates or inputs named;
**Counterexample** shows a hypothesis cannot be dropped or a claim fails; **Impossibility** rules
out every choice in a stated class.

| Result | Theorems | Kind | Rests on |
| --- | --- | --- | --- |
| Free Dirac equation, Clifford relations and minimum of four components | `derive_free_dirac`, `standard_dirac_iff` | Conditional | Free equation inputs above, no P1–P5 |
| Spin response from a nonzero spacelike transfer | `pauli_read`, `static_tensor_zero`, `pauli_gauge`, `spin_response` | Identity | Clifford relations, on-shell spin sums and specified spin channel |
| Magnetic response from normalized spin states | `states_sum`, `read_currents`, `triangle_not_two_terms`, `axis_spectrum`, `axis_schwinger`, `axis_nested` | Conditional | Spin interpretation, QED vertex and for the nested result one polarization insertion |
| Real-time vertex, contour rotation, regulator removal and Schwinger term | `rotate_triangle`, `feynman_vertex`, `causal_moment`, `schwinger_causal`, `causal_spin` | Conditional | QED vertex, charge normalization for the spin result |
| Finite transfer, cutoff and arbitrary vector spectra | `shape_derivative`, `cutoff_band`, `spacelike_band`, `regulator_error`, `spectrum_limit` | Conditional | QED vertex, integrable weighted static response |
| Comparison with a classical bound and with the measured anomaly | `classical_vs_quantum`, `schwinger_test` | Conditional | stationary moment hypotheses for the first, data for the second |
| Pair production density and the discontinuity of the logarithm | `phase_derivative`, `density_cut`, `optical_check`, `polarization_dispersion` | Conditional | single-particle measures and optical rule |
| Transverse four-dimensional polarization tensor and charge subtraction | `single_surface`, `bubble_tensor`, `bubble_ward`, `polarization_limit`, `cut_representation` | Conditional | regulated Euclidean loop |
| Charge-subtracted analytic photon line, absolute bounds, spectral insertion and unique nested limit | `complex_read`, `complex_ward`, `photon_continues`, `from_bubble`, `nested`, `shift_iff`, `electron_shift`, `muon_shift` | Conditional | one polarization insertion, no supplied pair spectrum or precomputed magnetic kernel |
| Same two-loop polarization contribution in two representations at every positive mass ratio | `causal_lepton`, `causal_pair`, `folded_limit`, `insertion_iff` | Conditional | one polarization insertion |
| Explicit heavy-lepton remainder and muon and tau contributions | `heavy_bound`, `muon_both`, `tau_prediction`, `muon_scale` | Conditional | one insertion and benchmark intervals |
| Unique optimal momentum for one proportional bound on a vector spectrum | `best_bracket`, `unique_probe`, `spectral_probe`, `signed_counterexample` | Theorem and counterexample | positivity and finite reading |
| Sharp closed range for three moments, with realizations | `three_moments`, `sharp_interval`, `interior_attained`, `spectrum_realization` | Theorem | positive finite inverse masses and stated moments |
| Leading electron hadronic term and sensitivity to the unknown spectrum | `shape_ppm`, `electron_central`, `electron_box`, `causal_hadron`, `box_realized` | Conditional | dispersive input, three moments and frozen scale |
| Reduction in allowed width from one to three moment intervals | `bell_de_rafael`, `first_extremes`, `normalization_floor`, `extra_moments_gain`, `gain_vs_trap` | Conditional | common two-pion cutoff, 2018 error intervals, fixed masses and coupling |
| Finite chains from the tensor to either spin reading | `tensor_chain`, `chain_dispersion`, `line_continues`, `spectral_moment`, `reading_iff` | Conditional | Repeated insertions with the stated regulator and order of limits |
| Maximal closed-loop topology and reversal | `maximal_chain`, `example_proper`, `triangle_cancel`, `triangle_nonzero` | Conditional | Graph scope and matching scalar factors |
| Least term, growth, first Borel pole, finite block and cutoff | `electron_certificate`, `three_lepton_certificate`, `first_pole`, `borel_exact_disk`, `pole_divergence` | Conditional | Chain family and benchmark ranges as specified |
| Signed spectra and the optimal uniform multiplier | `inverse_rules`, `both_signs`, `exact_iff`, `exact_minimum`, `fifth_gain` | Theorem | Pair interval and moment conditions, relative integrand errors |
| Best absolute integral and exact powers with condition one | `sign_free`, `exact_classification`, `Static.dual_bound`, `Static.certify`, `simultaneous`, `magnetic_classification`, `magnetic_strict` | Theorem | Stated spectra, positive coupling and momentum, mass windows for the three-lepton result |
| Optimal interpolation, worst-case recovery and precision at which another moment helps | `optimal_nodes`, `universal_recovery`, `extra_moments`, `calibrated_static`, `when_useful`, `decision_examples` | Theorem | Noisy spectra as above, positive spacelike momentum for the pointwise results |
| Every positive mass admits standard modes and a nonzero solution | `every_positive_mass`, `free_mass_not_unique` | Theorem | ħ ≠ 0 |
| Zero mean velocity and rotating rest correlations | `zero_mean`, `rest_axes`, `spinor_circle` | Identity | specified spin and phase conventions |
| A free solution whose current follows the boosted helix | `paired_solution`, `paired_current_field`, `helix_tangent` | Construction | equal weights, boost along x |
| A null current forces zero canonical tensor for a massive pair at ±k. Two positive energies allow at most two null phases. | `tensor_factor`, `null_forces_zero_tensor`, `positive_interference`, `positive_null_phases` | Conditional and counterexample | wave bilinears above |
| A continuum of positive energies gives a null circular current with positive local energy density | `shell_solution`, `match_ring`, `spectrum`, `packet_trace`, `packet_helix` | Construction | Reduced integrals, prescribed radius and cutoff |
| Probability-weighted mean squared speed is below one, and long-time average probability in a fixed tube goes to zero | `mean_speed_bound`, `residence_bound` | Conditional estimates | Probability and Fourier inputs above |
| The sourced Maxwell–Dirac equations and charge normalization cannot select one positive mass | `coupled_change_mass`, `coupled_mass_not_unique` | Impossibility | Maxwell–Dirac inputs above |
| Fixing both complete histories in mass or energy units cannot select the scale, even with the rest condition and both moment ratios | `profile_mass_not_unique`, `dilate_magnetons`, `change_energy`, `energy_scale_not_unique` | Impossibility | Maxwell–Dirac and scale tests above |
| A fixed external ruler and one weighted charge reading select one dilation of a given shape | `one_ruler_selects_scale`, `matched_ruler`, `ruler_controls` | Theorem | unit charge at time zero, k > 0 and reading in (0,1) |
| The leading frequency pair admits every positive data pair. A lifetime tests the fit, with explicit rejection margins. The corrected cubic has a unique inverse on its increasing branch. | `spectral_ruler`, `spectral_pair_exists`, `spectral_triple_iff`, `spectral_leading_excluded`, `spectral_rescaling`, `hyperfine_inverse` | Conditional | Positronium spectroscopy |
| Exactly one positive profile above a = 1/4 at fixed finite cutoff and zero source, none at or below it. Dilation transports the cutoff. | `ladder_threshold`, `positive_unique`, `gap_shoot`, `crossing`, `LadderGap.dilate` | Conditional | Ladder gap, nonnegative constant coefficient, a ≤ 2 for crossing |
| A weak gauge interaction requires a source of at least 83% at the electron test point. A contact term instead requires a coupling within 3 × 10⁻⁴² of critical. | `electron_test`, `slope_window`, `contact_hierarchy` | Conditional | Ladder gap with coefficient ceiling or contact term |
| The shift in the log squared hierarchy lies between 2.45 and 3.75. A frozen integer multiple of lab α misses. The three required strengths have decreasing steps. | `miransky`, `planck_multiplier`, `multiplier_no_integer`, `charged_spacing`, `charged_integer_cost`, `fundamental_cost` | Conditional | Ladder gap and hierarchy tests |
| The linear mass equation and both boundaries reduce to a Kummer equation and a two-by-two determinant test. | `kondo_to_moment`, `moment_to_kondo`, `moment_to_kummer`, `kummer_to_moment`, `kummer_boundaries`, `kummer_determinant` | Conditional | Screened gap, linear test and external basis |
| The nonlinear integral and differential formulations agree. Positive branches exist for both smooth profiles, while a weak cutoff excludes positive solutions. | `running_of_integral`, `RunningGap.integral`, `screen_shoot`, `screen_forward`, `running_gap_excluded` | Conditional | Screened gap, screening profiles |
| One Tricomi zero controls every endpoint to within 300(T+1)⁷ exp(−T) in W. Critical coupling 1.999534168 to nine places. | `screen_limit`, `screen_b_root`, `RunningGap.tricomi_bound`, `tricomi_limit_iff`, `tricomi_critical` | Conditional | Screened gap, T ≥ 86 |
| Switching profiles shifts T by 5/3 within 10⁻²⁰. No integer strength multiplier hits any of the three hierarchy intervals. | `screen_threshold_shift`, `screen_mass_ratio`, `screen_laboratory`, `screen_twelve`, `screen_integer_test` | Conditional | Screening profiles and specified comparison inputs |
| The inverse coupling approaches d from below by K exp(−T) T^(11/2) to leading order. The squared mass fraction divided by the coupling excess tends to zero. | `ScreenBranch.uniform_leading`, `ScreenBranch.below_limit`, `ScreenBranch.half_exponent`, `ScreenBranch.pure_ratio_zero`, `ScreenBranch.corrected_ratio` | Conditional | Screened scaling |
| The exact linear boundary problem has positive solutions at every sufficiently large T. The ratio of nonlinear to linear corrections is asymptotic to T/10. | `linear_test`, `linear_root`, `linear_fixed_length`, `linear_leading`, `ScreenBranch.compare_linear` | Conditional | Screened scaling |
| For increasing inverse input s the leading reference mass fraction is exp((d−σ−s)/2). The massive and log hierarchy difference approaches 5/3 from below. | `ScreenBranch.offset_examples`, `ScreenBranch.input_leading`, `ScreenBranch.mass_prefactor`, `ScreenBranch.mass_correction`, `ScreenBranch.shift_correction`, `ScreenBranch.shift_below` | Conditional | Screened scaling |
| The one-species regulated differential and integral equations agree both ways. The square-root exponent in the bare coupling survives with a logarithmic factor of power −11/4. | `rw_iff`, `rw_exists`, `rw_excluded`, `rw_polarization`, `rw_scaled`, `rw_mass_law` | Conditional | Regulated differential equation |
| One Fourier mode is equivalent to the charged Dirac equation with mass squared M² + k² and charge κk. The boundary fixes kR modulo integers. | `circleMode_iff`, `circleMode_test`, `circleMode_current`, `circle_twist` | Conditional | Product direction, nonzero field for twist necessity |
| A flat geometric contribution can supply less than 10⁻²¹ of the electron charge in magnitude. | `circle_charge_scale`, `equal_charge_equal_mass`, `flat_charge_scale`, `circle_ruler`, `geometric_fraction` | Conditional | Geometric charge, electron interval |
| Curved charge bounds the mean spinor amplitude. Concentration forces a small invariant scalar gap. | `kosmann_pairing`, `spin_charge_integral`, `spin_gap`, `geometric_gap`, `spin_orbit`, `spin_flat_control`, `electron_concentration`, `electron_neutral` | Conditional | Curved spinor and geometric charge |
| In six dimensions the orbit-space diameter times mass exceeds 22 million and at least two million positive neutral modes lie below the electron. | `spin_diameter`, `neutral_tower`, `six_diameter`, `six_tower` | Conditional | Curved spinor, geometric charge, heat and scalar modes |
| Reflection bounds the third mass by mμ + 2mₑ. There are ≥33 vectors below the tau on the generated line, ≥133 if all three sit on one integer line. | `family_reflection`, `reflection_sharp`, `family_crowding`, `family_steps`, `line_crowding` | Conditional | Momentum levels |
| Tau muon-to-electron branching ratio below 2 × 10⁻⁹ for reflection, ≥0.9998 for equal log gaps, between 0.9725 and 0.9726 for Koide | `tau_phase_integral`, `tau_phase_threshold`, `tau_ratio_reflection`, `tau_ratio_logarithmic`, `tau_ratio_koide` | Conditional | Tau comparison |
| Koide's equality gives an ordered root. Adding phase 2/9 fixes a ratio outside the measurement window at every scale. | `koide_heaviest`, `koide_ruler`, `koide_phase_family`, `fixed_phase_ratio`, `fixed_phase_shift` | Conditional | Lepton mass patterns |
| Degree five or less leaves arbitrarily close competitors. A sixth-degree sum of squares can select any supplied triple. | `symmetric_five`, `symmetric_flat`, `symmetric_competitor`, `sextic_selection` | Theorem | Symmetric potential tests |
| Minimum coefficient heights are 1151 or 3343 with exact Koide, and 14 in either relaxed window. All are attained. | `family_vertex_general`, `sextic_coefficient_bound`, `sextic_coefficient_attained`, `tight_coefficient_bound`, `tight_coefficient_attained`, `relaxed_coefficient_bound`, `relaxed_coefficient_attained` | Theorem | Symmetric potential tests, stated windows |
| The two stress exchanges cancel and the total trace is mψ̄ψ | `matter_exchange`, `radiation_exchange`, `coupled_conserved`, `coupled_trace` | Theorem | smooth coupled equations |
| One return gives zero energy at zero bare mass or with a null current almost everywhere | `recurrent_stress`, `recurrent_energy`, `massless_recurrent`, `null_recurrent` | Conditional | time-dependent energy and return, any coupling |
| Absolute energy is strictly less than m for a charged returning wave | `recurrent_split`, `recurrent_speed`, `recurrent_strict` | Conditional | same inputs, normalization, m > 0 and q ≠ 0 |
| Nonzero energy at m = 0 forces stress to large distances under the two uniform bounds | `finite_trace`, `coupled_escape`, `massless_confined`, `travelling_stress` | Conditional and counterexample | time-dependent energy, no return required |
| At full bare rest energy the long-time mean charge above any positive speed vanishes | `uniform_envelope`, `confined_speed`, `confined_rest`, `fast_charge_vanishes` | Conditional | confinement, normalization and m > 0 |
| Field energy controls the charge inside any moving ball, including the proposed zitter radius | `ball_tests`, `charge_in_ball`, `moving_ball_charge`, `zitter_field_cost` | Theorem | Gauss's law, moving charge inputs above |
| The free displacement matrices give an exact divergence in the coupled energy calculation | `displacement_divergence`, `displacement_cancel`, `field_variance` | Theorem | normalization and finite squared action for the integral estimate |
| Quantitative energy gap on return, or a stress tail at full mass energy if a core persists | `recurrent_charge_gap`, `recurrent_zitter_gap`, `half_charge_gap`, `zitter_stress_escape` | Conditional | finite slab bounds, m > 0 for the test at 1/(2m) |
| At full energy the mean charge in every fixed-size moving region vanishes | `confined_trace`, `field_energy_vanishes`, `confined_charge_vanishes` | Conditional | normalization, stress confinement, m > 0, q ≠ 0, uniform action bound |
| A single weighted reading U forces field energy at least kq²U²/π² on its slice | `radialWeight_energy`, `weighted_gauss`, `ruler_transport` | Theorem | Gauss, C² potential, unit charge, integrable field energy, k > 0. The transport estimate uses the Dirac equation |
| One initial reading and one return give a lower bound on m² and a conditional nine ppm test | `return_limits`, `recurrent_ruler_gap`, `ruler_mass_lower`, `half_reading_gap` | Conditional | initial reading and elapsed time above |
| Gauss excludes two constant kinetic time rates even on a short open interval | `dirac_transport`, `clock_commutator`, `rate_projection`, `gauss_rigidity`, `no_fixed_rates` | Theorem | rate tests, no return |
| Strict scalar and variance bounds for charged waves | `pure_kinetic_time`, `mean_scalar_strict`, `kinetic_residual`, `kinetic_variance_strict`, `field_variance_strict` | Theorem | rate tests |
| A calibrated wave determines m, while aggregate measurements give strict mass bounds | `kinetic_mass_reading`, `same_history_same_mass`, `finite_mass_interval`, `recurrent_mass_interval`, `mass_interval_examples` | Theorem | inverse mass measurements |
| Both signed sector means fall below their rest values, with difference 2m exactly at E = 0 | `beta_sector_weights`, `kinetic_time_mean`, `returning_beta_rates` | Conditional | positive m and return of the momentum density, q ≠ 0 |
| A rigid relative clock would force orthogonal sectors, with lightlike or zero current at 2m | `relative_rate_scalar`, `relative_clock_scalar`, `relative_clock_energy`, `relative_clock_orthogonal`, `relative_clock_null` | Theorem | relative rate test, even without spatial integrability |
| Finite charge rules out a rigid nonzero relative rate even with an arbitrary shared phase | `clock_free_patch`, `free_density_laplacian`, `no_integrable_root`, `clock_product_zero`, `relative_clock_vacuum`, `no_relative_clock` | Theorem | relative rate test |
| Two local density-matrix readings can reject all nonzero rigid rates | `clock_readout_iff`, `no_density_matrix_clock`, `two_clock_readings` | Theorem | relative rate test, solution-dependent bound |
| The free pair keeps exact time and a smooth envelope can normalize a trial clock | `paired_rest_current`, `paired_rest_clock`, `paired_readout`, `normalized_clock_trial` | Controls | positive m, coupling omitted for the free pair |
| A visible rigid relative clock in an arbitrary real potential fixes m and forces speed variation somewhere | `clock_visible_overlap`, `relative_clock_mass`, `readout_mass`, `clock_current_square`, `clock_speed_varies` | Theorem | clock in a prescribed field |
| Two magnetic zero modes in opposite sectors give a normalized clock with the same initial data at every mass | `loss_zero_mode`, `lossClock_dirac`, `lossClock_readout`, `lossClock_mass`, `silent_loss_mode`, `lossClock_gauss`, `resizedClock_initial` | Controls | prescribed magnetic example |
| The axial dipole follows from static density and the direction of flow | `mean_flux_zero`, `static_mean_current`, `hopf_dipole`, `lossClock_dipole` | Theorem | finite charge with uniform signed speed along the unit Hopf direction on the slice |
| For this pair the peak dipole times field energy gives the helicity in current units | `hopf_scaled_integrals`, `hopf_dipole_energy`, `loss_clock_helicity`, `loss_peak_magnetons`, `loss_peak_cost` | Theorem | prescribed magnetic example |
| The prescribed family has finite nonzero spatial zero modes exactly at q ≠ 0 and ∣g∣ = 3, 5, 7, … | `hopf_spin_alignment`, `hopf_positive_amplitude`, `magnetic_flat_vacuum`, `hopf_amplitude`, `hopf_slice_spectrum`, `hopf_spectrum` | Theorem | prescribed Hopf family |
| Products of linear factors give normalized clocks at every positive allowed field strength and every mass | `hopf_raise`, `hopfMode_dirac`, `hopfWeight_pos_iff`, `hopfClock_charge_iff`, `hopfClock_scaled`, `hopf_not_self` | Controls | prescribed Hopf family |
| The overlap of the two sectors determines the entire dipole signal. Helicity bounds the absolute dipole times field energy sharply. | `integratedOverlap_eq_iff`, `hopf_dipole_time`, `hopf_helicity_spectrum`, `hopf_helicity_sharp`, `hopfClock_cost` | Theorem | prescribed Hopf family |
| At g = 5 a round density permits an identically zero dipole and a locally visible clock. For unitary pairs the largest absolute dipole at unit length is 1/3. | `hopfMix_round_iff`, `hidden_clock`, `rotatedPair_examples`, `unitary_dipole_bound` | Theorem | linear Hopf pairs |
| Three signed readings determine the whole current and yield a correlation cos(2mΔt) at any length | `unitary_spatial_current`, `unitary_correlation`, `lengthCorrelation_unitary`, `unitary_first_zero` | Theorem | unitary pairs, calibrated time |
| Three exact snapshots at incommensurate gaps determine the nonnegative mass. Arbitrarily large aliases remain at finite precision. A half-turn prior gives a sharp stability bound. | `correlation_three_times`, `uniform_grid_alias`, `finite_speed_alias`, `correlation_stability`, `stability_attained` | Theorem | linear pairs and sampling inputs |
| All finite spatial zero modes at positive g = 3 + 2k are pairs of degree-k homogeneous forms, with unique mass evolution | `hopf_slice_forms`, `hopf_time_unique`, `hopf_pair_classification` | Theorem | prescribed Hopf family |
| Constant density on one sphere forces the whole profile. A nonzero round mode exists exactly at ∣g∣ = 3, 5 for nonzero q. | `radial_shell_iff`, `hopf_shell_density`, `hopf_round_spectrum`, `hopf_seven_nonradial` | Theorem | prescribed Hopf family |
| Four signed speeds distinguish the two round strengths at one time with sharp Euclidean separation 1/√2 | `round_readings`, `hopf_three_uniform`, `round_scatter`, `scatter_distance`, `scatter_examples` | Theorem | round density test |
| The same four numbers can fit both round strengths only at per-site error at least √2/8. Equal-mass examples reach the threshold. | `round_precision`, `round_precision_attained` | Theorem | round density test |
| Every positive-density event in a finite magnetic zero mode has a unique global current curve. Nonzero mass forces a spatial return and excludes any lightlike segment. | `hopf_current_exists_unique`, `hopf_run_return`, `hopf_no_null_interval`, `hopf_no_zitterPos` | Theorem | prescribed current curves |
| The midpoint signed speed fixes the chord for known mass and curvature. For positive m the maximum displacement is 1/m, attained only on a straight line. | `hopf_current_chord`, `hopf_current_displacement`, `hopf_displacement_strict`, `lossClock_diameter` | Theorem | prescribed current curves |
| From a lightlike crossing to the first stop the spatial path has length 1/(2m). A circle of that radius gives precisely one radian. | `hopf_first_stop`, `hopf_spatial_ruler`, `hopf_stop_coincides`, `hopf_stop_inverse`, `hopf_matched_radius` | Theorem | positive m, prescribed current curves |
| The normalized equal pair realizes the exact massless helix, a one-radian excursion or any positive integer number of turns before reversal | `massless_equator`, `equator_one_radian`, `equator_whole_turns` | Controls | prescribed current curves |
| A rotating lightlike pattern requires 2m = nω, with 1 ≤ n ≤ k at strength magnitude 3 + 2k. Every allowed winding has a normalized example. | `ring_necessary`, `hopf_ring_spectrum`, `level_ring_spectrum` | Theorem | prescribed rotating patterns |
| One round shell forces strength magnitude 5, two moving fibres, zero axial dipole and angular rate 2m. The allowed heights and radii trace a torus. | `ring_five`, `round_shell_ring`, `round_level_spectrum`, `rotated_zero_torus` | Theorem | prescribed rotating patterns |
| Light-speed labels select two equatorial values or a full mass interval at variable height. The angle with the current is 45° or 135°. | `round_zitter_spectrum`, `round_mass_interval`, `round_level_angle` | Conditional | unit field length, round density |
| The normalized sector overlap gives a local clock where visible. Even instantaneous tangency isolates massive lightlike events. Nearby speeds give the absolute mass. | `current_contrast_mass`, `hopf_current_isolated`, `light_speed_mass`, `velocity_residual` | Theorem | prescribed current curves, calibrated time |
| At strength magnitude 5 one flash with its current direction gives the instantaneous velocity field. Two positions alone give a folded cosine of the mass phase. | `round_flash_map`, `round_flash_dipole`, `round_flash_correlation`, `two_flash_mass` | Theorem | prescribed flash paths |
| With one round shell a path at speed at most V requires 2m ≤ (1+√2)V. A dipole term strengthens the bound. Equality forces uniform motion on the inner equator. | `round_track_bound`, `round_track_dipole_bound` | Theorem | prescribed flash paths |
| Every allowed constant speed occurs. Without the round shell every positive speed occurs at each positive m and every allowed strength magnitude above three. | `round_track_spectrum`, `round_track_light`, `hopf_track_spectrum` | Theorem | prescribed flash paths |
| The spot's speed perpendicular to the field determines the mass from local qB at any prescribed field length. A single snapshot is insufficient. | `round_spot_transverse`, `mass_from_local_field`, `meridian_wrong_mass` | Theorem | magnetic crossing and orbit tests |
| Constant speed and distance from the center force a horizontal circle or a meridian. A harmonic ellipse with accumulating flashes must be one of these circles. | `round_spherical_tracks`, `round_ellipse_tracks`, `round_ellipse_spectrum` | Theorem | magnetic crossing and orbit tests |
| At light speed the distance 1/(2m) from the field center selects two masses. Measuring from the orbit center permits the whole interval. | `round_zitter_radius`, `round_orbit_center`, `round_orbit_radius` | Theorem | magnetic crossing and orbit tests |
| A constant field magnitude along a unit-speed track is 5 or 10 critical fields. The energy cost has a sharp lower bound, above 2,228 rest energies at the stated coupling. | `scaled_light_field_spectrum`, `track_energy_speed`, `track_energy_cost`, `track_energy_attained` | Theorem | magnetic crossing and orbit tests |
| The velocities through a given flash form a line. Every allowed tangent occurs on an analytic repeating track. At a fixed speed there are zero, one or two choices. | `scaled_flash_tangents`, `scaled_tangent_extension`, `scaled_flash_choices`, `scaled_flash_speeds` | Theorem | flash velocities and returns |
| Returning to a field line takes a whole number of cycles. The constructed tracks return to their starting position in exactly one. | `scaled_fibre_return`, `repeating_first_return` | Theorem | flash velocities and returns |
| For a speed cap V the sharp thresholds on mℓ are ≤ 2V at launch, < 2V on an open interval and ≤ (1+√2)V/2 for all time. | `scaled_launch_spectrum`, `scaled_window_spectrum`, `scaled_all_time_spectrum`, `launch_energy_attained` | Theorem | flash velocities and returns |
| For ‖g‖ = 3 + 2k, every track has a first field-line return after n cycles, 1 ≤ n ≤ k. All k masses fit one circle with the same current velocity. | `scaled_fibre_clock`, `scaled_first_five`, `mass_from_fibre_time`, `common_track_masses` | Theorem | first field-line period |
| The norm of every homogeneous monomial in physical volume follows from one integral identity. | `weighted_divergence_zero`, `hopf_weight_balance`, `monomialWeight_exact`, `hopfPair_power_charge` | Theorem | spatial normalization at unit field length |
| Any two allowed masses can match in all four current components on a moving field line. Comparing any lower winding with k gives exactly two tori and excludes a third mass on the same rotating path. | `fibre_match_spectrum`, `two_tori`, `no_top_triple`, `seven_match_iff` | Theorem | matched detectors |
| One fixed probe and the first period resolve all candidates. In the unit-speed example at strength magnitude seven it reads speeds zero and one a quarter lap later. | `scaled_flash_speed`, `delayed_mass`, `quarter_lap_test`, `twin_circle` | Theorem | matched detectors and first field-line period |
| A local density matrix with first derivatives fixes the mass at any lightlike event of positive density. Its entire history allows either one mass or all masses. | `coherenceMass_dirac`, `flash_coherence_mass`, `density_mass_spectrum` | Theorem | Local inverse inputs |
| The same unit-charge spinor solves Dirac at every mass with a scalar potential offset. The field tensor stays fixed. | `one_spinor_all_masses`, `mass_difference_shell`, `asymptotic_mass_unique`, `mass_offset_external` | Theorem | Real prescribed potentials, nonzero charge for the example |
| In a known field one component can fix m. With the wave as sole source, two independent components computed from D yield m and q² together. | `chartPotential_dirac`, `field_component_mass`, `density_source_identity`, `mass_and_charge`, `unequal_mass_vacuum` | Theorem | Local self-field data |
| A finite steady current with positive density everywhere has a mass identifiable from at most two spacetime neighborhoods of D, even at unknown charge. | `stationary_source_rank`, `stationary_density_readout`, `stationary_two_neighborhoods`, `stationary_density_mass_unique` | Theorem | Stationary current inverse problem, conditional on a solution |
| A common gain on D leaves m fixed. For D′(x) = g D(rx) the exact alternatives are m′ = rm and q′²g = q²r³ if σ ≠ 0 somewhere. | `coupled_gain`, `coupled_sign`, `stationary_gain_comparison`, `stationary_calibration_iff` | Theorem | Stationary current inverse problem |
| Two local weighted integrals of D identify m where ζ ≠ 0. Common gain cancels. A measured error margin bounds the mass error. | `axial_divergence`, `local_axial_mass`, `local_snapshot_mass`, `axialRatio_gain`, `axialRatio_error` | Theorem | Axial measurements |
| Net spin forces a reading at every sufficiently small nonzero wave number. A fixed initial wave without the timing condition admits all masses. | `polarized_snapshot_mass`, `spin_dipole_rule`, `movie_sine_balance`, `polarized_movie_mass`, `moving_snapshot_alias` | Theorem | Axial measurements |
| Spin fraction s and squared axial width X satisfy X ≥ 2[s + (1 − s) log(1 − s)]. X ≤ 1 gives s < 0.81332. The entire curve is sharp in prescribed fields. | `spin_test`, `spin_width_bound`, `snapshot_spin_width`, `movie_spin_width`, `sharp_aligned_width`, `sharp_spin_width`, `channel_reading` | Theorem | Spin and thickness |
| Integrated absolute z spin projection falls strictly below integrated density, even if the local signs vary. | `aligned_field_zero`, `aligned_density_flat`, `aligned_slice_zero`, `movie_spin_strict`, `normalized_spin_strict` | Theorem | Full polarization |
| Fully aligned self-sourced infinite sheets exist at every m > 0. Their peak absolute log-density slope is 2m. Finite secants miss it strictly. | `aligned_sheet_exists`, `axial_sheet_ruler`, `axial_sheet_samples`, `aligned_external_exists` | Theorem | Full polarization, electrostatic sheet family and external control |
| On return, a spin measurement and width further constrain the coupled energy and speed gap. | `recurrent_axial_projection`, `recurrent_spin_sine`, `recurrent_spin_width` | Theorem | Spin and thickness, coupled hypotheses |
| Global sheets realize the simultaneous reading even at zero field. The wave and all first and second derivatives can agree for different masses and charges. | `planar_global`, `planar_perturbed_global`, `exists_planar_reading`, `planar_two_jet_alias` | Theorem | Stationary sheets, no normalization |
| In the scalar sheet test, three derivatives generically determine m. Six recover both parameters on the stated domain, and five can fail. | `sheet_third`, `sheet_read_correct`, `sheet_sixth_sharp`, `sheet_five_solution`, `sheet_symmetric_control` | Theorem | Stationary sheets, calibrated density |
| In the static pair the central magnetic field determines m when r ≠ 0. Finite field energy then forces m = 0. | `tiltWave_inverse`, `tilt_field_mass`, `tilt_field_escape`, `finite_tilt_mass` | Theorem | Static inverse examples |
| Magnetic uncertainty for a whole wave on one slice and over time | `planeSpin_identity`, `pauli_integral`, `density_sobolev_sum`, `magnetic_momentum`, `slice_uncertainty`, `slice_moment`, `mean_radius`, `slab_radius` | Theorem | magnetic uncertainty inputs, no field equations |
| A returning wave of mean rms radius ≤ 1/(2m) requires Ω > 2.405m | `kinetic_time_square`, `recurrent_time_budget`, `recurrent_time_radius`, `recurrent_size_cost`, `recurrent_zitter_rate` | Conditional | kinetic time momentum and return, no return deadline or action ceiling |
| Finite-time energy floors above 5.35m or 1.94m without any return | `field_energy_ceiling`, `radius_energy`, `compact_energy_floor`, `compact_clock_floor` | Conditional | same size and coupling, with the respective action or Ω ceiling |
| Initial half-reading or initial rms radius gives a gap over 0.25% or 2.3% | `ruler_transport_sharp`, `travel_budget`, `mean_uncertainty`, `recurrent_uncertainty`, `initial_half_cost`, `initial_radius_cost` | Conditional | one-instant comparisons above |
| Explicit finite-time bound at all signed energies, including incomplete returns | `energyDefect_virial`, `field_defect_increment`, `ruler_growth`, `ruler_virial_bound`, `recurrent_log_gap` | Conditional | initial reading, finite action, indicated interval bounds for the linear forms and integrable weighted differences for the virial form |
| At full energy the accumulated trace error grows at least logarithmically | `dirac_continuity`, `travel_increment`, `transport_field`, `field_increment`, `weighted_growth`, `traceGap_log_lower` | Conditional | normalization, m > 0, q ≠ 0, uniform action bound, no return |
| Sublogarithmic virial change on a sequence with uniformly bounded mean squared action implies −m < E < m | `coupled_virial`, `virial_diverges`, `sublog_virial_strict`, `travelling_virial` | Conditional and example | signed virial change and spatial action above |
| Bounded virial change on a sequence permits a sparse or rising action bound | `bounded_virial_alternative`, `sparse_virial_strict`, `log_square_virial_strict` | Conditional | weaker action bounds above |
| Negative frequency and no normalized massless stationary state for 0 < a < 2^(1/4) | `dilation_test`, `poisson_bounds`, `screened_sign`, `no_massless_screened` | Conditional | stationary identities above, including the scalar gauge at infinity |
| RMS radius exceeds 1,145 times 1/(2m) and RMS current speed is below 0.002673 | `electron_bounds`, `electron_spread`, `electron_speed` | Conditional | stationary tests at positive m and 0 < a ≤ 1/137 |
| Any ball of radius 1/(2m) carries at most five parts per billion | `electron_ball`, `green_density`, `electron_peak`, `peak_ball` | Conditional | same regime, localization inputs |
| Current dipole below 1 + a²/2 magnetons, below one in total-energy units for a definite projection | `Balance.field_moment`, `anomaly_comparison`, `gordon_estimate`, `Balance.energy_moment` | Conditional | same regime, magnetic moment inputs |
| The order-ε² correction cancels in bare-mass units for ε² = 1 − (ω/m)² | `choquard_coefficients`, `branch_cancellation`, `no_field_control` | Conditional | weak branch inputs and explicit errors |
| The next coefficient C₄ is at most −1093/189000, so the bare moment falls below one for sufficiently small positive coupling | `response_flux`, `shear_sign`, `fourth_negative`, `weak_moment_sign`, `coupling_limit`, `no_fixed_cutoff` | Conditional | fourth-order response above, no finite cutoff inferred |
| The tension fits any positive mass. A classical current with g = 2 has at least 4/3 of the reference smearing. | `any_mass`, `moment_bound`, `incompatible` | Conditional | classical comparisons |
| The normalized Breit amplitudes at Q and 2Q violate a common-flow bound | `no_common_flow` | Conditional | nonzero transfer, fixed normalization |
| At zero mass the dispersion law leaves the mass matrix unconstrained | `massless_beta_free` | Counterexample | |
| Matrix Dirac equation ⇔ Dirac–Hestenes, free and with a potential | `diracMatrix_iff`, `diracMatrixA_iff` | Equivalence | Dirac representation |
| Canonical form `ψ = (ρe^{Iβ})^{1/2} R` for `ψψ̃ ≠ 0`; factorization `λ V ½(1+σ₃) W̃` for `ψψ̃ = 0` | `canonical_form`, `singular_factor` | Theorem | |
| Fierz identities; the current is future-pointing, timelike or lightlike | `fierz`, `current_future`, `current_dichotomy` | Theorem | |
| Spin group = even elements with `RR̃ = 1`; all rotors orthochronous | `mem_spinGroup_iff`, `spin_orthochronous` | Theorem | |
| Plane wave solves ⇔ `p = m v`; the frame turns at `2m/ħ` in every frame | `movingWave_iff`, `movingWave_frame`, `movingWave_zitter` | Dirac | free plane waves |
| Helix radius `ħ/2m`; `m r ∧ ṙ` is the spin | `moving_zitter_radius`, `moving_spin` | Conditional | P1 (P5 for "angular momentum") |
| A local gauge removes the zitter rotation; the phase rate is arbitrary; the covariant frequency is `2m/ħ` | `zitter_gauged_away`, `phase_frequency_arbitrary`, `covariant_frequency` | Dirac | minimal coupling |
| No gauge-invariant function of `ψ` locates the charge | `no_gaugeInvariant_offset` | Impossibility | |
| Gordon decomposition; magnetization `(e/m) S` | `gordon`, `gordon_charge` | Dirac | |
| P4 ⇒ Lorentz force and spin precession by one law; BMT agrees ⇔ `g = 2`; Zeeman shift of one Bohr magneton | `field_velocity`, `field_spinVector`, `bmt_iff_g_eq_two`, `zeeman_shift` | Conditional | P4 |
| P4 along a plane wave ⇔ `eA₀·v = 0`; a mixed-frequency solution violates P4 at every rate | `planeWave_P4_iff`, `mixedWave_not_P4` | Counterexample | coupled Dirac–Hestenes equation |
| Eikonal limit: Lorentz force in every gauge; spin left free | `eikonal_lorentz`, `eikonal_spin_free` | Conditional | eikonal approximation |
| First order in `ħ`: `ψ/√ρ` obeys P4 with `g = 2`; non-vacuous in a crossed field | `semiclassical_P4`, `crossed_semiclassical` | Dirac | WKB ansatz, flow of the current, gauge `eA·v = 0` |
| Dirac's aether gauge `eA = v` breaks P4 along every plane wave | `planeWave_P4_diracGauge` | Counterexample | |
| Two positive-energy plane waves give every Takabayasi angle; a mixed-sign solution passes through `ψψ̃ = 0` | `twoWave_any_positive`, `mixedSign_singular` | Counterexample | free Dirac–Hestenes equation |
| Tetrode momentum density is zero at rest; its antisymmetric part is `I(∇∧s)`; the Belinfante flow `½∇×s` carries the spin | `tetrode_rest`, `tetrode_skew`, `belinfante_derived`, `belinfante_angular_momentum` | Dirac | Hestenes' form of the Tetrode tensor |
| Pauli spinors: the Gordon spin current is `2e/m` times the Belinfante momentum; co-moving charge gives `g = 1` | `gordon_twice_belinfante`, `comoving_charge_g1` | Conditional | Pauli spinors at rest; classical moment |
| No orbit carrying the spin as `m r ∧ ṙ` has Dirac's moment | `orbital_moment`, `no_orbit_gives_g2` | Impossibility | classical moment, P5 |
| A charge on P1's circle radiates without bound as `v → 1`; over `mc²` per turn at `v = 0.9` | `circlePower_tendsto`, `zitter_radiates_rest_energy` | Conditional | Liénard, P1, `α ≥ 1/138` |
| Laue: a compactly supported, periodic, conserved traceless tensor with `T⁰⁰ ≥ 0` vanishes; so does such a source-free Maxwell field | `laue`, `maxwell_laue` | Theorem | Maxwell for the second |
| A ring of radius `ħ/2m` gives a third of Dirac's Darwin term; every orbit has `g = 1` | `ring_darwin_third`, `point_charge_dilemma` | Conditional | fields acting at the charge; Darwin coefficient |
| Under P4 the zitter phase drops out of the dynamics | `zitter_phase_decouples` | Conditional | P4 |
| A free electron cannot absorb a photon; invariant mass `√3 m` at rest-frame energy `m`, `√5 m` at `2m`; head-on X-ray energies | `absorption_forbidden`, `deBroglie_invariant_mass`, `resonance_invariant_mass`, `headOn_to_rest` | Theorem | special relativity |
| Channeling resonance at momentum `n m² d/h`: `80.87 MeV/c` (de Broglie) and `161.75 MeV/c` (zitter) in Si `⟨110⟩` | `channeling_resonance`, `channeling_momenta` | Theorem | special relativity; numerical data |

## Deriving the free equation

Write the most general affine Hamiltonian at fixed nonzero mass as
`H(p) = mβ + ∑ pᵢαᵢ`. The constant matrix can always be divided by `m`. Lean proves that
completeness of the on-shell modes is equivalent to `H(p)² = (m² + ∑ pᵢ²) 1`.
At rest this gives `β² = 1`. Comparing opposite momenta and sums of momenta forces the
four matrices to square to one and anticommute in pairs. Conversely those relations suffice.

Setting `γ⁰ = β` and `γⁱ = βαᵢ` then gives the Minkowski Clifford relations. Multiplying the
quantized evolution equation by `β` gives exactly `iħ γ^μ ∂_μ Ψ = m Ψ`. Lean checks the
substitution on plane waves for `ħ ≠ 0`. The dimension is divisible by four, and an explicit
four-component realization recovers the project's `DiracMatrix`. The argument fixes the
relations while leaving a choice of matrix basis. It makes no claim that relativity alone
selects a first-order wave equation or determines electromagnetic coupling.

## Build and check

Install Lean with [elan](https://github.com/leanprover/elan), then:

```bash
git clone https://github.com/shreeve/zitter && cd zitter
lake exe cache get              # Mathlib build cache
lake build --wfail              # every proof; fails on any warning
lake env lean scripts/Axioms.lean   # every theorem rests only on the standard axioms
python3 scripts/check_names.py      # every theorem the docs cite exists
```

Build the papers with [Tectonic](https://tectonic-typesetting.github.io) using
`tectonic paper/zitter.tex`, `tectonic paper/correlations.tex`, `tectonic paper/self-field.tex`
and `tectonic paper/ruler.tex`. Build the gap-equation note with `tectonic paper/gap.tex`.
Run `python3 -B scripts/check_gap.py` for two independent forms of the numerical integration,
the inverse fits and checks of the input ranges. It uses the standard library.

Build the magnetic-moment paper with `tectonic paper/moment.tex`.
Run `python3 -B scripts/check_moment.py` with NumPy and mpmath for separate checks
of the spin projection, real-energy integrals with and without the analytic photon line,
polarization tensor, mass dependence,
polynomial certificate and moment enclosures. Lean does not call this script.

Build the two chain papers with `tectonic paper/chains.tex` and
`tectonic paper/dispersion.tex`. Run `python3 -B scripts/check_chains.py`
with NumPy, SciPy and mpmath for the spacelike coefficients, cutoffs,
threshold levels, independent magnetic integral and conditioning tests.
The `--plot` option prints the coordinates for the phase figure. Use
`python3 -B scripts/check_chains.py --weights 8` to export the roots of the
recommended polynomial for the three-lepton example with eight insertions.
Run `python3 -B scripts/check_interpolation.py` with Python 3.10 or newer and mpmath for a separate high-precision check of the subtraction formula.
The script supports powers 1 through 13 at the central inputs.

Build the screening note with `tectonic paper/screening.tex`.
Run `python3 -B scripts/check_screening.py` with NumPy, SciPy and mpmath
for the rational certificate, the linear boundary conditions, independent
quadrature and numerical integrations of the nonlinear problem.

Run `python3 -B scripts/check_screen_scaling.py` in the same environment
to compare two high-precision Taylor integrations to the determinant
calculation and check the finite linear correction at the same T.
It also solves the second-order equation directly and recomputes the
bare coupling difference using 72 decimal digits.
Build the compact geometry note with `tectonic paper/geometry.tex`.
Run `python3 -B scripts/check_geometry.py` for the scale, mode counts and
example with skipped levels. Use `python3 -B scripts/check_tau.py` to verify
the frozen file digest and independently integrate the three decay tests.
Both scripts use the standard library.

Run `python3 -B scripts/check_spectral_ruler.py` and `python3 -B scripts/check_lepton_ruler.py`
for the published-frequency reconstruction, lifetime test and the charged-lepton
calculations. Both use only the Python standard library.

Run `python3 scripts/mass_checks.py` for the exploratory numerical checks. Inverting
[Beck’s conjecture](https://arxiv.org/abs/0810.0752) with the stated
[Planck 2018](https://arxiv.org/abs/1807.06209) central values gives 0.49239 MeV,
3.64% below the reference electron rest energy. This model-dependent comparison
is outside the Lean proofs. No numerical electron mass has been derived.

Lean and Mathlib versions are pinned in `lean-toolchain` and `lake-manifest.json`.

With NumPy installed, run `python3 scripts/check_ring.py` to compare three-dimensional
quadrature of the original packet and its time derivative with the analytic ring values.
It also perturbs one angular weight as a negative control.

Run `python3 -B scripts/check_spots.py` with NumPy to test the rotating
pattern using the Dirac matrices. The script checks six windings and compares
the readings of a stationary probe, a probe initially moving with the current
and a probe following the pattern.
Run `python3 -B scripts/check_tracks.py` with NumPy for the two-position
clock, its long-gap control, spatial integration of the dipole, and speed
checks on sliding and current paths.
Run `python3 -B scripts/check_returns.py` with NumPy for field-line
periods, axial crossings, physical charge integrals, equal four-currents
at different masses and the fixed probe that separates them.
Run `python3 -B scripts/check_inverse.py` with NumPy for the local
density matrix, potential fit and the static wave and field derivatives.
Run `python3 -B scripts/check_sheets.py` with NumPy and SciPy for the
coupled inverse formulas. It computes the scalar derivatives with exact
fractions in the original components, tests the local phase formulas
and reconstructs parameters from sampled solutions. It also solves the
four-component axial sheet equation and measures the length from
density samples at three resolutions, varying gain and distance scale.
Run `python3 -B scripts/check_stationary.py` with NumPy for the signed
spatial Maxwell comparison. It integrates a rotating Gaussian flow
at two positions, varying the width and adding a gradient. This tests
the flow lemma independently of any spinor.
Run `python3 -B scripts/check_spin.py` with NumPy and SciPy for the
three channel equations, both mass readings, fixed-spin width
limits and a linear programming test on successively finer grids.

With NumPy and SciPy installed, run `python3 scripts/check_self_field.py` to solve
the stationary axisymmetric equations numerically, compare two evaluations of the
moment under refinement and test the original equations at sample points. These
residuals give a numerical check only.
Run `python3 -B scripts/check_response.py` to compute the fourth coefficient
from the radial variation and compare it with the nonlinear profiles. The
two radial formulas give about −0.01634329 for the coefficient of ε⁴.

## Files

Each file in [`Zitter/`](Zitter) covers one topic. The companion modules branch from
the free matrix derivation and the main spacetime-algebra development.

| File | Contents |
| --- | --- |
| `Minkowski`, `FreeDirac` | Shared coordinates and metric, then an independent derivation of the free matrix equation |
| `Vertex*`, `Schwinger`, `Magnetic*` | Magnetic projection, three propagators, one-loop response and comparisons |
| `Euclidean*`, `Wick*`, `LoopCoordinates`, `Causal*`, `PauliVillars` | Four-ball integral, real-energy contour, ultraviolet subtraction, static limits and spectra |
| `Breit*` | Normalized Dirac states, charge and spin readings, and the direct one-loop and nested limits |
| `Dressed*` | Analytic continuation, complex Ward cancellation, interchanges with the real-energy vertex, and the nested two-loop calculation |
| `Pair*`, `Electron*`, `Lepton*`, `Bubble*` | Two-body phase space, spectral and Euclidean polarization, exact two-loop term and heavy-lepton error |
| `Vector*`, `SpectrumCutoff`, `Hadron*` | Best single spacelike reading for a positive vector spectrum, leading hadronic term and information from one versus three moments |
| `Chain*` | Repeated loop insertions, graph topology, growth and cutoff, signed dispersion, optimal kernels, threshold classification and recovery from noisy data |
| `STA`, `Finite`, `Rotor` | The spacetime algebra `Cl(1,3)`, the `sta_norm` tactic, a norm, rotors in the spin plane |
| `Kinematics`, `Dirac`, `Lorentz`, `Covariance` | The helix; the Dirac–Hestenes equation and plane waves; Lorentz rotors; every frame |
| `Field`, `Gauge`, `Coupling` | P4 in a field; gauge freedom; minimal coupling and the covariant frequency |
| `Matrix`, `Canonical`, `Bilinear`, `Singular`, `SpinGroup` | The matrix equivalence; the canonical form; Fierz; spinors with `ψψ̃ = 0`; the spin group |
| `Gordon`, `Torque`, `Tetrode`, `Takabayasi` | Gordon decomposition and moments; `F = ∇∧A` and P4; energy-momentum tensors; Takabayasi angles |
| `Eikonal`, `Transport` | The WKB expansion: the eikonal limit and P4 at first order in `ħ` |
| `Belinfante`, `Laue`, `Aether`, `Circulation`, `Radiation` | The Belinfante tensor derived; Laue's theorem; Dirac's aether gauge; charge vs momentum circulation; radiation |
| `Resonance`, `Darwin` | Kinematics of resonance searches; the point-charge dilemma |
| `MassFreedom`, `MassAndMoment` | The free mass parameter, neutral support, and a shape-independent classical moment bound |
| `CorrelationCircle`, `TwoWavelengths` | Rest correlations, projections, operator moments and a finite-transfer test of classical currents |
| `BoostedPair`, `PairTensor` | A helical solution, its vanishing tensor, the general tensor factorization and a counterexample |
| `PositiveRing`, `RingTrace`, `MeanSpeed` | Positive shell modes, reduced packet on the ring and probability bounds |
| `MaxwellScaling`, `InteractionScaling`, `DilationTest` | Space-time dilation, pair interaction and the stationary compression test |
| `ScaleOrbit`, `ScaleStress`, `ScaleDecay`, `ScaleDynamics` | Classification by the rescaled fields, stress and time-integrated tests |
| `ScaleObservables`, `AbsoluteRuler`, `ScaleSelection`, `ScaleExamples` | Spin, dipole, angular momentum and the effect of an independent length |
| `SpectralRuler`, `HyperfineRuler` | Conditional two-frequency calibration and a third observable |
| `CircleMode`, `CircleReduction`, `CircleQuantization`, `GeometricCharge` | Horizontal lift in spacetime algebra and the flat charge constraint |
| `SpinKosmann`, `SpinChargePoint`, `SpinChargeIntegral`, `SpinRegularity`, `SpinGap`, `SpinControl` | Tested spin charge, regularization and saturation |
| `SpinNeutral`, `SpinConcentration`, `SpinElectron`, `SpinHeat`, `SpinTower` | Cost of concentration, transverse diameter and count of neutral modes |
| `FamilyLattice`, `FamilySteps` | Reflection and skipped momentum levels |
| `TauPhase`, `TauRatio`, `TauKoide` | Phase integral and three branching ratio bounds |
| `GapComparison`, `LadderGap`, `GapSource`, `GapSelection`, `GapDilation` | Source sensitivity, uniqueness and transport of a finite cutoff |
| `GapCrossing`, `GapMatching`, `ContactScale` | Euclidean crossing and the contact critical line |
| `GapAverage`, `GapVolterra`, `GapKernel`, `GapInitial`, `GapSlope`, `GapThreshold` | Regular initial solution, shooting and the exact threshold |
| `GapPhase`, `PhaseDelay`, `GapTangent`, `GapCompensation`, `GapHierarchy` | Bounds on nonlinear phase delay |
| `GapLogProfile`, `GapEnvelope`, `GapOscillator`, `MiranskyWindow` | Shifted sine comparison and finite error in exponential scaling |
| `GapInteger`, `GapFlavor`, `GapGauge` | Integer, flavor-spacing and frozen fixed-point tests |
| `KondoTransform`, `KummerTransform` | Reduction of the linearized equation and its finite boundary test |
| `ScreenCompare`, `ScreenCurve`, `ScreenBand`, `ScreenDistance`, `ScreenPath` | Rational certificate and endpoint bounds |
| `ScreenKernel`, `ScreenInfrared`, `RunningGap`, `ScreenIntegral` | Integral equation, derivative of the running coefficient and ratio bounds |
| `ScreenInitial`, `ScreenShoot`, `LogScreen` | Existence by shooting and regulated logarithm |
| `ScreenTransport`, `ScreenError`, `ScreenDifference`, `ScreenAgreement`, `ScreenLimit` | Uniform agreement and a unique limiting inverse coupling |
| `ScreenMoment`, `ScreenPolarization`, `ScreenDerivative`, `ScreenStandard`, `ScreenMultiplier` | Massive threshold and lepton tests |
| `TricomiIntegral`, `TricomiEquation`, `TricomiRoot`, `TricomiPath`, `TricomiLimit` | A real integral formula for the common endpoint |
| `TricomiScale`, `TricomiMode`, `TricomiGrowth` | Positive integrated and mass modes, normalization and power bounds |
| `ScreenBranch`, `ScreenData`, `ScreenStart`, `ScreenReference` | Long nonlinear branches, low-momentum estimates and comparison profiles |
| `ScreenWronskian`, `ScreenCorrection`, `ScreenRelative`, `ScreenProfiles`, `ScreenShape` | Weighted determinant, mass profile and limiting derivative |
| `ScreenIntegralLimit`, `ScreenLeading`, `ScreenScaling` | Leading correction, mean-field exponent and logarithmic factor |
| `ScreenLinear`, `ScreenLinearTest`, `ScreenPrimitive`, `ScreenLinearRoot`, `ScreenLinearScale` | Finite linear boundary test, existence and comparison to the nonlinear correction |
| `ScreenInput`, `ScreenInputMass` | Direct expansion at large inverse input and sign of the offset correction |
| `ReviewWeight`, `ReviewFlux`, `ReviewToGap`, `ReviewFromGap`, `ReviewCoupling` | Roberts–Williams regulated equation, equivalence and bare coupling law |
| `LeptonRuler`, `LeptonPhase`, `LeptonProduct`, `LeptonWindow` | Conditional charged-lepton relations, phase and product bounds |
| `SymmetricPowers`, `SymmetricSlice`, `SymmetricFlat`, `OrderedMasses`, `SexticSelection` | Degree threshold for selection of a distinct triple |
| `FamilySextic`, `ShapeMinimum`, `SexticCoefficients`, `TightSpectrum` | Integer sextic coefficients on the exact Koide circle |
| `FamilySpread`, `SpreadWindow`, `SpreadBound`, `SpreadExample` | Sensitivity of the integer bound to a change of spread |
| `MaxwellStress`, `MatterStress`, `TotalStress` | Pointwise stress exchange, trace, total conservation and energy on return |
| `Recurrent`, `RecurrentSpeed`, `StrictEnergy` | Virial theorem for integrable stresses, charge-weighted speed and strict bound |
| `FiniteVirial`, `StressEscape`, `TravellingStress`, `ConfinedMotion`, `StressEnvelope` | Nonperiodic bounds on stress and motion, travelling pulse and a sufficient localization test |
| `SpatialTest`, `CapacityProfile`, `BallCapacity`, `GaussCharge`, `MovingCharge` | Compact tests and the field-energy cost of charge in a moving ball |
| `DiracDisplacement`, `ColumnVariance`, `KineticVariance`, `ChargeGap`, `ZitterRadius`, `ConfinedCharge` | Displacement divergence, spatial kinetic energy and bounds for a charged core |
| `DiracContinuity`, `CurrentTravel`, `TransportRadius`, `GapGrowth`, `MomentumVirial`, `ChargeExamples` | Charge transport over disjoint intervals and strict energy test at arbitrarily late times |
| `RulerIntegral`, `RulerGradient`, `RulerCutoff`, `RulerGauss` | Energy and slope of the radial test, compact approximation and one-slice field bound |
| `RulerTransport`, `RulerReturn`, `ScaleCosts`, `RulerGrowth` | Initial reading, mass and energy, finite-time bounds including the virial correction |
| `ThreeLines`, `SliceSobolev`, `DensityUncertainty`, `DensityMoment` | Three-direction integral estimate and two spatial uncertainty bounds |
| `SpatialMomentum`, `SpinorParts`, `SpinCurvature`, `PauliIntegral` | Density gradients, magnetic spin term and integrated Pauli identity |
| `MagneticUncertainty`, `ActionCutoff`, `SliceUncertainty`, `SliceMoment` | Magnetic screening bound and cutoff removal |
| `MeanTravel`, `MeanUncertainty`, `MeanRadius` | Averaging with a single initial observation or freely moving centers |
| `RadiusEnergy`, `TimeMomentum`, `ClockUncertainty`, `RadiusCost`, `InitialCost` | Energy, size, kinetic time momentum and numerical tests |
| `GaussRigidity`, `DisplacementProjection`, `ClockCommutator`, `NoFixedRates` | Gauss obstruction and fixed kinetic time rates |
| `StrictSlab`, `StrictVariance`, `MassInterval` | Strict scalar, projected variance and algebraic mass intervals |
| `KineticMass`, `MassBounds`, `SectorRates` | Mass from a calibrated history, aggregate bounds and signed sector means |
| `CurrentClock`, `LocalClock`, `SectorOverlap`, `SpinContrast` | Rate identities, local balance and a conserved spin contrast |
| `ShiftGradient`, `ClockHarmonics`, `ClockField` | Weighted commutator, third harmonic and pointwise orthogonality |
| `LocalSquareRoot`, `SectorPair`, `PairedActions`, `ChargeCancellation` | Opposite connections and the local free spatial equation |
| `SpatialLaplacian`, `FreePatch`, `RootRigidity`, `NoRelativeClock` | Local harmonicity, integral rigidity and exclusion on a finite slice |
| `RelativeControls`, `ClockReadout`, `ClockWitness` | Free and localized trials, phase-independent data and a two-reading bound |
| `ClockMass`, `ClockSpeed`, `MeanFlux` | Mass from relative timing, squared speed and the net current of a finite wave |
| `LossYau`, `LossDerivative`, `LossEquation`, `LossField` | Prescribed magnetic zero mode, matrix Dirac equation and field strength |
| `LossCurrent`, `LossClock`, `LossReadout` | Normalization, visible and silent controls and the Gauss test |
| `HopfMoment`, `HopfField`, `ResizedClock` | Axial moment, helicity, energy and independent variation of size and mass |
| `SpinFrame`, `FrameDirection`, `ZeroModeSquare`, `FrameKinetic` | Rotating Pauli frame and the square of the spatial equation |
| `KineticComponent`, `HopfAlignment`, `HopfTransport`, `HopfGap` | Weighted cutoff, spin alignment and exclusion of weak fields |
| `HopfCoordinates`, `HopfOrbit`, `HopfPhase`, `HopfQuantization`, `MagneticVacuum` | Closed curves, phase condition and both signs of the field |
| `HopfLinear`, `HopfIncrement`, `HopfRaise`, `HopfProduct` | Raising the amplitude by two with linear factors |
| `HopfMode`, `HopfWeight`, `HopfClock`, `HopfSpectrum` | Normalization, full Dirac solutions and the exact list of amplitudes |
| `SectorCoherence`, `HopfSignal`, `HopfCost` | Integrated sector overlap, sharp dipole bound and normalized helicity |
| `LinearWeights`, `LinearPairing`, `LinearModes`, `RotatedPair` | Exact spatial weights, orthogonality and the dipole of two linear modes |
| `BalancePoint`, `LocalProbe`, `UnitaryMix`, `UnitarySpeed` | Cancellation, signed current at three locations and complex mixing |
| `ThreeReadings`, `CorrelationTime`, `ThreeTimes`, `SamplingAlias` | Time correlation at any length, exact mass identification and finite precision |
| `TripleGeometry`, `SampleStability`, `VelocityMap`, `LinearConverse` | Sharp error bound, spatial reconstruction and test for round density |
| `HopfChart`, `HopfFibres`, `HopfScalar`, `FibreDensity`, `ShellDensity` | Coordinates along and across field lines, and the one-sphere density test |
| `PauliRatio`, `PauliDirection`, `HopfQuotient`, `QuotientSymbol`, `HopfSection`, `HopfGrowth` | Holomorphic ratio on a chart and a polynomial growth bound |
| `HopfForm`, `HopfFactors`, `HopfPair`, `HopfTime`, `HopfClassification` | Homogeneous polynomials, factorization and complete positive-field classification |
| `PolynomialPolarization`, `PairRank`, `RoundAmplitude`, `RoundSpectrum`, `RoundShape` | Rank obstruction and characterization of the two round families |
| `RoundReadings`, `RoundContrast`, `RoundGap`, `RoundPrecision` | Extension of the three-reading clock to either orientation and a sharp four-reading test |
| `HopfArclength`, `HopfLines`, `CurrentSteps`, `HopfRate`, `HopfLineRate` | Unit field lines, uniqueness of current curves and their signed speed |
| `MassArc`, `HopfRun`, `HopfReturn` | Global motion, reversal and exclusion of a massive lightlike segment |
| `HopfBend`, `HopfCurvature`, `HopfCircle`, `HopfChord`, `HopfDisplacement` | Exact shape, chord formula and maximum displacement |
| `PathTravel`, `FirstStop`, `SpatialRuler`, `StopChord`, `MatchedRadius` | Distance to rest, invariance under a change of parameter and counting turns |
| `EquatorMotion`, `EquatorStops` | Straight and circular examples, a massless helix and a one-radian excursion |
| `NullHelix`, `RingRatio`, `RingSpot`, `RingContinuation`, `RingWinding`, `RingDegree` | Positive-density null events, analytic continuation and the winding constraint |
| `PairNormalization`, `RingSpectrum`, `RingDiagonal`, `DiagonalLocus`, `RingContrast`, `RingFive` | Normalized examples, complete two-fibre locus at strength five and density contrast |
| `RoundRing`, `RoundRingSpectrum`, `LevelRing`, `LevelProjection`, `LevelTorus`, `LevelSpectrum` | Round shell, projected rotation and the torus of allowed horizontal circles |
| `RingEndpoints`, `RoundMassInterval`, `LevelAngle`, `RingTangency`, `RotatingTorus` | Endpoint radii, conditional mass interval, inclination and a single wave with all the circles |
| `SectorContrast`, `ContrastLight`, `SignedPair`, `ContrastTransport`, `ContrastDerivative`, `ContrastReadout`, `TangentIsolation` | Relative phase and isolation of null events for arbitrary paths tangent at one point |
| `CurrentCone`, `ConeReference`, `ConeLimit`, `LightSpeedMass`, `VelocityResidual` | A speed-only mass limit, dependence on the tangent and a residual formula |
| `TiltedCircle`, `NullTrack`, `SlidingTrack` | Exact tracer, rotating and sliding labels, launch angle and reunions |
| `HopfMetric`, `FlashClock` | Angular speeds, instantaneous field from a flash, mass from two locations |
| `TrackArgument`, `TrackPenalty`, `InnerCircle` | Bounded angle, averaging over four phases, sharp speed bound and its equality case |
| `ColumnScale`, `TrackBound`, `TrackSpectrum` | Normalization, dipole correction and constant-speed existence with and without roundness |
| `CrossingMass`, `MagneticCrossing`, `MagneticScale` | Velocity across the local magnetic field, measured mass and arbitrary field length |
| `PhaseRigidity`, `SphereRates`, `Meridian`, `SphericalTracks`, `SphereSpectrum` | Classification at fixed distance and speed, examples and the two equators |
| `PolynomialTrack`, `Ellipse`, `EllipseTracks`, `EllipseSpectrum` | Analytic continuation, the outer Fourier coefficients, allowed axes, frequencies and centers |
| `MagneticSpectrum`, `TrackEnergy` | Constant field levels, sharp energy cost and the wrong-mass control |
| `PeriodicPhase`, `PeriodicLift`, `FlashTangent`, `TangentLine`, `FlashChoices` | Prescribed phase rates, repeating tracks, attainable velocities and their count |
| `FlashReturn`, `HopfLabel`, `LaunchBound`, `LaunchSpectrum` | Returns to one field line, duration of a speed cap and sharp one-event cost |
| `ProjectiveRoots`, `RotatingRatio`, `LocalFibre`, `FibrePeriod`, `LabelClock` | Polynomial root counts, unique continuation along a track and first field-line return |
| `ReturnCircle`, `WindingAlias`, `ReturnMass` | Common orbits at prescribed speed realizing every possible mass at a fixed return time |
| `WeightedFlux`, `HopfFlux`, `MonomialWeight`, `PowerCharge` | Integration by parts at infinity and exact physical norms of all Hopf powers |
| `RingPower`, `PowerLock`, `ChargeMatch`, `MatchedModes` | Normalized pairs with equal density on a torus and identical current on the moving fibre |
| `FixedFlash`, `DelayMass`, `FibreMatch`, `FibreSpectrum` | A delayed speed reading and the possible masses for identical travelling measurements |
| `CircleModulus`, `RingProfile`, `TopWinding`, `WeightShape`, `TwoTori`, `TwinCircle` | Classification with the highest winding, exclusion of triples and a unit-speed example |
| `MassFrame`, `DiracInverse`, `MassResolution` | Real Clifford projections, all compatible potentials of one wave and the minimum residual |
| `DensityJet`, `CoherenceMass`, `MassOffset`, `InverseExamples` | Potential-independent reading from local derivatives, the mass spectrum and a normalized counterexample to uniqueness |
| `TiltWave`, `TiltPotential`, `TiltEnergy` | Static family at the lightlike limit, central field test and a finite-energy obstruction |
| `PhaseGradient`, `PotentialData`, `FieldInverse`, `SourceInverse` | Local phase, fields and simultaneous recovery of mass and squared charge |
| `CompactContinuation`, `PlanarComparison`, `PlanarWeight`, `PlanarGlobal` | Continuation on compact sets and global bounds for stationary sheets |
| `PlanarNeighborhood`, `PlanarSlope`, `PlanarWave`, `PlanarMaxwell` | Small initial fields, matrix Dirac equation and Maxwell source |
| `PlanarJet`, `PlanarResponse`, `PlanarReading`, `PlanarSpinorJet`, `PlanarSharp` | Independent readings and the limits of second derivatives |
| `PlanarSeries`, `PlanarDerivatives`, `SheetRead`, `SheetSharp`, `SheetExample` | Density derivatives, scalar recovery and the order-six example |
| `FluxMonotonicity`, `StaticExpansion`, `StaticFlux` | A monotone observable of a finite flow and the derivative of the expansion |
| `RadialMeanTest`, `SpatialMean`, `StaticEnvelope` | Bounds for nonnegative subharmonic functions with integrable Laplacian |
| `SpatialGaussian`, `GaussianPair`, `GaussianScale`, `GaussianLimits` | Gaussian pairing, scale differentiation and its two limits |
| `SpatialCorrelation`, `AmpereTest`, `LaplacianCutoff`, `GaussianAmpere`, `AmpereSign` | Testing the spatial Maxwell equation using translated fields |
| `StaticRigidity`, `StaticMaxwell`, `StationaryDirection`, `StationarySource` | Normalized steady current and exclusion of a constant source ratio |
| `LocalSource`, `StationaryReadout`, `StationaryControls`, `CoupledGain`, `StationaryCalibration` | Local parameter comparison, examples and the role of calibration |
| `CompactSignal`, `SineTest`, `AxialColumn`, `AxialIdentity`, `AxialRatio`, `AxialWindow`, `AxialFourier`, `SpinDipole` | Local weighted mass and spin readings on spacetime and on a slice |
| `TimeIntegrated`, `AxialTransport`, `AxialMovie`, `MovieDipole`, `AxialProjection`, `SpinBudget` | Endpoint correction and the energy estimate on a time interval |
| `SpinWindow`, `SpinLimit`, `SpinTest`, `SpinEnvelope`, `SpinWidth` | Spatial divergence tests and the logarithmic spin bound |
| `PolarLine`, `PolarChannel`, `LaplaceCylinder`, `RoundedCylinder`, `ChannelData`, `ChannelSharp`, `SnapshotControls` | Confined prescribed-field solutions, full polarization and the snapshot counterexample |
| `BentColumn`, `BendData`, `BendSign`, `BendCore`, `BendGeometry`, `BendExponent`, `BendDirection`, `BendAmplitude`, `BentWave`, `BentField` | Static channels with a varying spin direction and zero spatial current |
| `TranslatedGaussian`, `BendProfiles`, `BentIntegrals`, `BendMoments`, `BendLimit`, `ClippedExponential`, `BendIntegralLimit`, `BendTarget`, `SharpPartial` | Transverse integration, sharp axial moments and exact targeting of the spin |
| `TransverseWidth`, `SideChannel`, `SideWidth`, `SharpSpin` | Zero spin projection and sharpness at every polarization |
| `AlignedColumn`, `AlignedSplit`, `AlignedCurvature`, `AlignedField` | Transverse field exclusion on fully polarized patches |
| `AlignedMaxwell`, `AlignedSlice`, `AlignedMovie` | Strict spin projection from the Maxwell source and finite integrated number |
| `AxialSheetODE`, `AxialSheetGlobal`, `AxialCrossing`, `AxialSheetRuler`, `AxialSamples`, `AxialSheet`, `AlignedExamples` | Exact electrostatic sheets, peak log slope, finite sampling bias and controls |
| `EnergyDefect`, `FieldIncrement`, `TransportField`, `ActionWeight`, `LogGrowth`, `ActionAlternative` | Interval field costs, logarithmic growth and sparse observations |
| `SelfField`, `CoulombBounds`, `StationaryBounds` | Stationary balance, pair estimates, speed and concentration |
| `StaticPotential`, `PoissonTests`, `Screening` | Potential matrix, magnetic cancellation and gap identities |
| `Yukawa`, `DiracGreen`, `PeakDensity` | Kernel integrals, matrix Green estimate and local charge ceiling |
| `AxialMoment`, `PairMoment`, `MomentCeiling`, `FieldMoment` | Angular identity, cancellation of the origin and current dipole bounds |
| `WeightedSpin`, `WeightedGordon`, `Directional`, `AxisGordon`, `AxisEnergy` | Definite angular projection, longitudinal compression and energy comparison |
| `WeakBranch` | Leading radial coefficients and a finite remainder estimate |
| `ChoquardSlope`, `RadialShell`, `RadialResponse` | Monotone logarithmic slope, shell bounds and the radial differential system |
| `ResponseFlux`, `ResponseComparison`, `ResponseShear` | Exact derivative eliminating the monopoles and a comparison with translated profiles |
| `ResponseSeed`, `ResponseCrossing`, `ResponseBound` | Seed shape, kinetic crossing and a pointwise inequality for the fourth coefficient |
| `FourthOrder`, `ResponseProjection`, `MomentLimit` | Radial integration, angular projection, sign and coupling limit |

## Scope

Not formalized: the validity of the WKB expansion (its form is assumed), the matrix equivalence
in representations other than Dirac's, and Hestenes' identification of the Takabayasi angle with
the duality angle of the ambient field. The classical self-field calculation bounds
a proposed contribution to the magnetic moment. The separate QED calculation covers the
one-loop Pauli form factor and a single vacuum-polarization insertion. The other two-loop
diagrams, the complete experimental prediction, existence and stability of localized states
and the qualitative parts of Hestenes (2025) remain outside the formalization.

## Citing

See [CITATION.cff](CITATION.cff). References are in the paper.

## License

Apache 2.0; see [LICENSE](LICENSE).
