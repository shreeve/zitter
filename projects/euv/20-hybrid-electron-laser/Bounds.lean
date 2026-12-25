import Std

/- Conditional certificates. All quantities use rational arithmetic, W and micrometres.
   The scattering envelope, geometry, and outward rounding are physical or numerical
   inputs. This file checks their consequences, not the electrodynamics. -/
namespace EUV

-- t is laser rms duration / electron rms duration.
theorem duration (t : Rat) : 2*t ≤ 1+t*t := by
  have h : 0 ≤ (t-1)*(t-1) := by
    rcases Rat.nonneg_total (t-1) with h | h
    · exact Rat.mul_nonneg h h
    · have hh := Rat.mul_nonneg h h
      grind
  grind

-- p is an upper bound candidate for the coherent power, d lower-bounds
-- waist^2 * radius^2 / (1+t^2), n bounds the numerator per unit t.
theorem cap (p t n d : Rat) (hp : 0 ≤ p) (ht : 0 ≤ t) (hd : 0 < d)
    (h : p*d*(1+t*t) ≤ n*t) (C : Rat) (hc : 0 ≤ C) (hn : n ≤ 2*C*d) :
    p ≤ C := by
  have hdur := duration t
  have hd0 : 0 ≤ d := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hdur (Rat.mul_nonneg hp hd0)
  have h2 := Rat.mul_le_mul_of_nonneg_right hn ht
  by_cases good : p ≤ C
  · exact good
  have gt : C < p := by grind
  have gt' := Rat.mul_lt_mul_of_pos_right gt hd
  by_cases h0 : t = 0
  · subst t
    have hC := Rat.mul_nonneg hc hd0
    grind
  have pos : 0 < 2*t := by grind
  have final := Rat.mul_lt_mul_of_pos_right gt' pos
  grind

theorem infrared (p i t : Rat) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hi : i ≤ 1.11*0.03/140)
    (h : p*(140*30)*(1+t*t) ≤ 1.11*66000*0.020*t) :
    p+i ≤ 0.175 := by
  have H := cap p t (1.11*66000*0.020) (140*30) hp ht (by decide +kernel) h
    0.1745 (by decide +kernel) (by decide +kernel)
  grind

theorem carbonDioxide (p i t : Rat) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hi : i ≤ 11.4*0.03/1490)
    (h : p*(1490*9.5)*(1+t*t) ≤ 11.4*675000*0.0019*t) :
    p+i ≤ 0.517 := by
  have H := cap p t (11.4*675000*0.0019) (1490*9.5) hp ht (by decide +kernel) h
    0.5165 (by decide +kernel) (by decide +kernel)
  grind

#print axioms duration
#print axioms cap
#print axioms infrared
#print axioms carbonDioxide
end EUV

namespace EUV
-- If the Doppler factor squared stays in a specified interval and is positive,
-- enclose the factor itself by rational bracketing of the two square roots.
theorem enclose (d lo hi m M : Rat) (hd : 0 < d) (hl : 0 < lo) (hu : 0 < hi)
    (h1 : m ≤ d*d) (h2 : d*d ≤ M) (hm : lo*lo ≤ m) (hM : M ≤ hi*hi) :
    lo ≤ d ∧ d ≤ hi := by
  constructor
  · by_cases done : lo ≤ d
    · exact done
    have lt : d < lo := by grind
    have a := Rat.mul_lt_mul_of_pos_left lt hd
    have b := Rat.mul_lt_mul_of_pos_right lt hl
    grind
  · by_cases done : d ≤ hi
    · exact done
    have lt : hi < d := by grind
    have a := Rat.mul_lt_mul_of_pos_left lt hu
    have b := Rat.mul_lt_mul_of_pos_right lt hd
    grind

def tracks (L d : Rat) : Prop :=
  0 < d ∧ L/(1.005*13.635) ≤ d*d ∧ d*d ≤ L/(0.995*13.365)

-- The incoming pump contributes less than 1.4% of the output photon energy.
-- A decelerating electron loses at most 255500*(Din-Dout) eV, since
-- gamma = (D + 1/D)/2 and the reciprocal term increases as D falls.
-- "budget" is an input from this one-pass, on-axis, one-photon model.
theorem loss1030 (x y P : Rat) (hx : tracks 1030 x) (hy : tracks 1030 y)
    (budget : 0.986*P ≤ 0.5*0.0077*255500*(x-y)) : P < 131 := by
  have a := enclose x 8.66977 8.80081 _ _ hx.1 (by decide +kernel)
    (by decide +kernel) hx.2.1 hx.2.2 (by decide +kernel) (by decide +kernel)
  have b := enclose y 8.66977 8.80081 _ _ hy.1 (by decide +kernel)
    (by decide +kernel) hy.2.1 hy.2.2 (by decide +kernel) (by decide +kernel)
  grind

theorem loss10600 (x y P : Rat) (hx : tracks 10600 x) (hy : tracks 10600 y)
    (budget : 0.986*P ≤ 0.5*0.0077*255500*(x-y)) : P < 420 := by
  have a := enclose x 27.81264 28.233 _ _ hx.1 (by decide +kernel)
    (by decide +kernel) hx.2.1 hx.2.2 (by decide +kernel) (by decide +kernel)
  have b := enclose y 27.81264 28.233 _ _ hy.1 (by decide +kernel)
    (by decide +kernel) hy.2.1 hy.2.2 (by decide +kernel) (by decide +kernel)
  grind
#print axioms enclose
#print axioms loss1030
#print axioms loss10600
end EUV
