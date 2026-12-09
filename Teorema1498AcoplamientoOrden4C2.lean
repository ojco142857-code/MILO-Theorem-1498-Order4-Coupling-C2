import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Teorema #1498 del Índice Maestro de MILO — Extracto puro (`acoplamiento_orden4_Nst_cuadrado_Q9_y_nD_impar_c2`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/ReciprocidadGaussPos2_CierreSC10_SC2_y_Orden4C2_8_138.lean`, líneas 1064–1302 (Sección 8.138).

Acoplamiento incondicional de orden `d^4` entre `C^2 * N_*` y `D * Q_9`, escalado automático
bajo `Q_9 = y^2` (rama `−`), forzado automático bajo `D * n_D = s^2` con `v_q(D)` impar
(rama `+`) y asimetría explícita en soporte unitario (`G' ∣ D` y `D ∣ G'`) en `c = 2`.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_138

def CoprimoZ (a b : ℤ) : Prop := ∃ u v : ℤ, u * a + v * b = 1

private lemma coprimoZ_dvd_of_dvd_mul {a b c : ℤ} (hcop : CoprimoZ a b) (hd : a ∣ b * c) :
    a ∣ c := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hd with ⟨k, hk⟩
  refine ⟨u * c + v * k, ?_⟩
  calc
    c = (u * a + v * b) * c := by rw [huv]; ring
    _ = a * (u * c) + v * (b * c) := by ring
    _ = a * (u * c) + v * (a * k) := by rw [hk]
    _ = a * (u * c + v * k) := by ring

private lemma coprimoZ_pow2_left {a b : ℤ} (hcop : CoprimoZ a b) : CoprimoZ (a ^ 2) b := by
  rcases hcop with ⟨u, v, huv⟩
  refine ⟨u ^ 2, 2 * u * a * v + v ^ 2 * b, ?_⟩
  have hsq : (u * a + v * b) ^ 2 = 1 := by rw [huv]; ring
  linarith [hsq]

private lemma coprimoZ_pow2_right {a b : ℤ} (hcop : CoprimoZ a b) : CoprimoZ a (b ^ 2) := by
  rcases hcop with ⟨u, v, huv⟩
  refine ⟨u ^ 2 * a + 2 * u * v * b, v ^ 2, ?_⟩
  have hsq : (u * a + v * b) ^ 2 = 1 := by rw [huv]; ring
  linarith [hsq]

private lemma int_prime_dvd_mul {ℓ : ℕ} {a b : ℤ} (hℓ : ℓ.Prime)
    (hd : (ℓ : ℤ) ∣ a * b) : (ℓ : ℤ) ∣ a ∨ (ℓ : ℤ) ∣ b := by
  have hnat : ℓ ∣ a.natAbs * b.natAbs := by
    rcases hd with ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    rw [← Int.natAbs_mul, hk, Int.natAbs_mul, Int.natAbs_natCast]
  rcases hℓ.dvd_mul.mp hnat with ha | hb
  · left
    rcases ha with ⟨t, ht⟩
    have hzt : (a.natAbs : ℤ) = (ℓ : ℤ) * (t : ℤ) := by rw [ht]; push_cast; ring
    cases Int.natAbs_eq a with
    | inl h => exact ⟨t, by linarith⟩
    | inr h => exact ⟨-(t : ℤ), by linarith⟩
  · right
    rcases hb with ⟨t, ht⟩
    have hzt : (b.natAbs : ℤ) = (ℓ : ℤ) * (t : ℤ) := by rw [ht]; push_cast; ring
    cases Int.natAbs_eq b with
    | inl h => exact ⟨t, by linarith⟩
    | inr h => exact ⟨-(t : ℤ), by linarith⟩

private lemma int_prime_dvd_sq {ℓ : ℕ} {a : ℤ} (hℓ : ℓ.Prime) (hd : (ℓ : ℤ) ∣ a ^ 2) :
    (ℓ : ℤ) ∣ a := by
  have h : (ℓ : ℤ) ∣ a * a := by simpa [sq] using hd
  rcases int_prime_dvd_mul hℓ h with h1 | h2
  · exact h1
  · exact h2

private lemma odd_pow_mul_sq_forces_dvd {q : ℕ} (hq : q.Prime) :
    ∀ (k : ℕ) {D0 nD s : ℤ}, ¬ ((q : ℤ) ∣ D0) →
      (q : ℤ) ^ (2 * k + 1) * D0 * nD = s ^ 2 → (q : ℤ) ∣ nD
  | 0, D0, nD, s, hD0, heq => by
      have hq_ne : (q : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hq.ne_zero
      have hq_s2 : (q : ℤ) ∣ s ^ 2 := ⟨D0 * nD, by rw [← heq]; ring⟩
      rcases int_prime_dvd_sq hq hq_s2 with ⟨s1, hs1⟩
      have hmul : (q : ℤ) * (D0 * nD) = (q : ℤ) * ((q : ℤ) * s1 ^ 2) := by
        calc (q : ℤ) * (D0 * nD) = (q : ℤ) ^ (2 * 0 + 1) * D0 * nD := by ring
          _ = s ^ 2 := heq
          _ = (q : ℤ) * ((q : ℤ) * s1 ^ 2) := by rw [hs1]; ring
      have hred : D0 * nD = (q : ℤ) * s1 ^ 2 := mul_left_cancel₀ hq_ne hmul
      have hdvd : (q : ℤ) ∣ D0 * nD := ⟨s1 ^ 2, hred⟩
      rcases int_prime_dvd_mul hq hdvd with h1 | h2
      · exact absurd h1 hD0
      · exact h2
  | k + 1, D0, nD, s, hD0, heq => by
      have hq2_ne : (q : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.ofNat_ne_zero.mpr hq.ne_zero)
      have hq_s2 : (q : ℤ) ∣ s ^ 2 := ⟨(q : ℤ) ^ (2 * k + 2) * D0 * nD, by rw [← heq]; ring⟩
      rcases int_prime_dvd_sq hq hq_s2 with ⟨s1, hs1⟩
      have hmul : (q : ℤ) ^ 2 * ((q : ℤ) ^ (2 * k + 1) * D0 * nD) = (q : ℤ) ^ 2 * s1 ^ 2 := by
        calc (q : ℤ) ^ 2 * ((q : ℤ) ^ (2 * k + 1) * D0 * nD)
            = (q : ℤ) ^ (2 * (k + 1) + 1) * D0 * nD := by ring
          _ = s ^ 2 := heq
          _ = (q : ℤ) ^ 2 * s1 ^ 2 := by rw [hs1]; ring
      have hred : (q : ℤ) ^ (2 * k + 1) * D0 * nD = s1 ^ 2 := mul_left_cancel₀ hq2_ne hmul
      exact odd_pow_mul_sq_forces_dvd hq k hD0 hred

private lemma bound_of_dvd_window {d S B : ℤ}
    (hd : 0 < d) (hS_ne : S ≠ 0) (hlow : -B < S) (hhi : S < B) (hdiv : d ∣ S) :
    d < B := by
  rcases hdiv with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; exact hS_ne hk
  have hk_cases : 1 ≤ k ∨ k ≤ -1 := by omega
  rcases hk_cases with hpos | hneg
  · have : d ≤ d * k := by nlinarith
    linarith
  · have : d ≤ -(d * k) := by nlinarith
    linarith

/-- Teorema #1498 del Índice Maestro de MILO (`acoplamiento_orden4_Nst_cuadrado_Q9_y_nD_impar_c2`). -/
theorem acoplamiento_orden4_Nst_cuadrado_Q9_y_nD_impar_c2
    {D Gp C F z aD nD Nst Q9 d : ℤ}
    (hnD : C ^ 2 * nD = D ^ 2 * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2))
    (hNst : C ^ 2 * Nst = D ^ 3 * Gp ^ 3 + 8 * z ^ 2 * (D * aD + 2 * F ^ 3 * z ^ 2) * (2 * D * aD - 3 * D * F * Gp + 8 * F ^ 3 * z ^ 2))
    (hQ9 : Q9 = 9 * D ^ 2 * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD - 3 * D * F * Gp + 6 * F ^ 3 * z ^ 2)) :
    (C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 - D * Q9 =
      8 * D ^ 2 * Gp ^ 2 * (9 * F ^ 2 * z ^ 2 - D * Gp)) ∧
    (d ∣ D → d ∣ Gp → d ^ 4 ∣ C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 - D * Q9) ∧
    (∀ (q : ℕ) (y : ℤ), q.Prime → (q : ℤ) ∣ D → (q : ℤ) ∣ Gp →
      CoprimoZ (q : ℤ) (96 * F ^ 3 * z ^ 4) → Q9 = y ^ 2 → (q : ℤ) ∣ aD →
      (q : ℤ) ^ 2 ∣ Q9 ∧ (q : ℤ) ^ 2 ∣ 3 * F * Gp + 2 * aD ∧
      (q : ℤ) ^ 3 ∣ C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 ∧
      (0 < F → 0 < Gp → F % 2 = 1 → Gp % 2 = 1 → -6 * F * Gp < aD → aD < 4 * F * Gp →
        (q : ℤ) ^ 2 < 11 * F * Gp)) ∧
    (∀ (q k : ℕ) (D0 s : ℤ), q.Prime → D = (q : ℤ) ^ (2 * k + 1) * D0 → ¬ ((q : ℤ) ∣ D0) →
      (q : ℤ) ∣ Gp → CoprimoZ (q : ℤ) C → CoprimoZ (q : ℤ) (32 * F ^ 3 * z ^ 4) →
      D * nD = s ^ 2 →
      (q : ℤ) ∣ nD ∧ (q : ℤ) ∣ aD ∧
      ((q : ℤ) ^ 2 ∣ nD → (q : ℤ) ^ 2 ∣ 3 * F * Gp + 2 * aD ∧
        (0 < F → 0 < Gp → F % 2 = 1 → Gp % 2 = 1 → -142 * F * Gp < 25 * aD → 25 * aD < 100 * F * Gp →
          (q : ℤ) ^ 2 < 11 * F * Gp))) ∧
    (0 < F → 0 < D → 0 < Gp → F % 2 = 1 → Gp % 2 = 1 → (F ^ 2 + 1) ^ 2 ≤ 4 * D * Gp →
      ((-6 * F * Gp < aD ∧ aD < 4 * F * Gp) ∨ (-142 * F * Gp < 25 * aD ∧ 25 * aD < 100 * F * Gp)) →
      (Gp ∣ D →
        ((CoprimoZ Gp (96 * F ^ 3 * z ^ 4) ∧ Gp ^ 2 ∣ Q9) ∨
         (CoprimoZ Gp (32 * F ^ 3 * z ^ 4) ∧ Gp ^ 2 ∣ nD)) →
        F ^ 2 * Gp < 484 * D ∧ Gp ^ 3 < 58564 * D) ∧
      (D ∣ Gp →
        ((CoprimoZ D (96 * F ^ 3 * z ^ 4) ∧ D ^ 2 ∣ Q9) ∨
         (CoprimoZ D (32 * F ^ 3 * z ^ 4) ∧ D ^ 2 ∣ nD)) →
        F ^ 2 * D ^ 3 < 484 * Gp ^ 3 ∧ D ^ 7 < 58564 * Gp ^ 5)) := by
  have hid4 : C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 - D * Q9 =
      8 * D ^ 2 * Gp ^ 2 * (9 * F ^ 2 * z ^ 2 - D * Gp) := by rw [hNst, hQ9]; ring
  have hd4_all : d ∣ D → d ∣ Gp →
      d ^ 4 ∣ C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 - D * Q9 := by
    rintro ⟨D1, hD1⟩ ⟨G1, hG1⟩
    rw [hid4]
    refine ⟨8 * D1 ^ 2 * G1 ^ 2 * (9 * F ^ 2 * z ^ 2 - D * Gp), ?_⟩
    rw [hD1, hG1]; ring
  have hS_ne_of : 0 < F → 0 < Gp → F % 2 = 1 → Gp % 2 = 1 → 3 * F * Gp + 2 * aD ≠ 0 := by
    intro _ _ hFo hGo h0
    set f0 : ℤ := F / 2
    set g0 : ℤ := Gp / 2
    have hF2 : F = 2 * f0 + 1 := by omega
    have hG2 : Gp = 2 * g0 + 1 := by omega
    have hodd : 2 * (6 * f0 * g0 + 3 * f0 + 3 * g0 + 1 + aD) + 1 = 0 := by
      rw [hF2, hG2] at h0; linarith
    omega
  have hQ9_tr2 : ∀ δ : ℤ, δ ∣ D → δ ∣ Gp → CoprimoZ δ (96 * F ^ 3 * z ^ 4) →
      δ ^ 2 ∣ Q9 → δ ^ 2 ∣ 3 * F * Gp + 2 * aD := by
    intro δ ⟨D1, hD1⟩ ⟨G1, hG1⟩ ⟨u, v, huv⟩ hQ2
    have hcop48_2 := coprimoZ_pow2_left (a := δ) (b := 48 * F ^ 3 * z ^ 4) ⟨u, 2 * v, by linarith⟩
    have hdiff1 : δ ∣ Q9 - 96 * F ^ 3 * z ^ 4 * aD := by
      refine ⟨D1 * (9 * D * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (aD - 3 * F * Gp)) +
        G1 * (144 * F ^ 4 * z ^ 4), ?_⟩
      rw [hQ9, hD1, hG1]; ring
    have hQ1 : δ ∣ Q9 := dvd_trans ⟨δ, by ring⟩ hQ2
    have ha : δ ∣ aD := by
      rcases hQ1 with ⟨kQ, hkQ⟩; rcases hdiff1 with ⟨k1, hk1⟩
      exact coprimoZ_dvd_of_dvd_mul ⟨u, v, huv⟩ ⟨kQ - k1, by linarith⟩
    rcases ha with ⟨a1, ha1⟩
    have hcub : δ ^ 3 ∣ Q9 - 48 * F ^ 3 * z ^ 4 * (3 * F * Gp + 2 * aD) := by
      refine ⟨9 * δ ^ 2 * D1 ^ 2 * G1 ^ 3 +
        8 * z ^ 2 * D1 * (3 * F * G1 + 2 * a1) * (a1 - 3 * F * G1), ?_⟩
      rw [hQ9, hD1, hG1, ha1]; ring
    rcases hcub with ⟨k3, hk3⟩; rcases hQ2 with ⟨kQ, hkQ⟩
    exact coprimoZ_dvd_of_dvd_mul hcop48_2 ⟨kQ - δ * k3, by linarith⟩
  have hnD_tr2 : ∀ δ : ℤ, δ ∣ D → δ ∣ Gp → CoprimoZ δ (32 * F ^ 3 * z ^ 4) →
      δ ^ 2 ∣ nD → δ ^ 2 ∣ 3 * F * Gp + 2 * aD := by
    intro δ ⟨D1, hD1⟩ ⟨G1, hG1⟩ ⟨u, v, huv⟩ hn2
    have hcop16_2 := coprimoZ_pow2_left (a := δ) (b := 16 * F ^ 3 * z ^ 4) ⟨u, 2 * v, by linarith⟩
    have hdiff1 : δ ∣ C ^ 2 * nD - 32 * F ^ 3 * z ^ 4 * aD := by
      refine ⟨D1 * (D * Gp ^ 3 + 8 * z ^ 2 * aD * (3 * F * Gp + 2 * aD)) + G1 * (48 * F ^ 4 * z ^ 4), ?_⟩
      rw [hnD, hD1, hG1]; ring
    have hn1 : δ ∣ nD := dvd_trans ⟨δ, by ring⟩ hn2
    have ha : δ ∣ aD := by
      rcases hn1 with ⟨kn, hkn⟩; rcases hdiff1 with ⟨k1, hk1⟩
      exact coprimoZ_dvd_of_dvd_mul ⟨u, v, huv⟩ ⟨C ^ 2 * kn - k1, by rw [hkn] at hk1; linarith⟩
    rcases ha with ⟨a1, ha1⟩
    have hcub : δ ^ 3 ∣ C ^ 2 * nD - 16 * F ^ 3 * z ^ 4 * (3 * F * Gp + 2 * aD) := by
      refine ⟨δ ^ 2 * D1 ^ 2 * G1 ^ 3 + 8 * D1 * z ^ 2 * a1 * (3 * F * G1 + 2 * a1), ?_⟩
      rw [hnD, hD1, hG1, ha1]; ring
    rcases hcub with ⟨k3, hk3⟩; rcases hn2 with ⟨kn, hkn⟩
    exact coprimoZ_dvd_of_dvd_mul hcop16_2 ⟨C ^ 2 * kn - δ * k3, by rw [hkn] at hk3; linarith⟩
  refine ⟨hid4, hd4_all, ?_, ?_, ?_⟩
  · intro q y hq hqD hqGp hcop96 hQ9_sq hqaD
    rcases hqD with ⟨D1, hD1⟩
    rcases hqGp with ⟨G1, hG1⟩
    have hq_Q9 : (q : ℤ) ∣ Q9 := by
      rcases hqaD with ⟨a1, ha1⟩
      refine ⟨D1 * (9 * D * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (aD - 3 * F * Gp)) +
        G1 * (144 * F ^ 4 * z ^ 4) + 96 * F ^ 3 * z ^ 4 * a1, ?_⟩
      rw [hQ9, hD1, hG1, ha1]; ring
    have hq_y : (q : ℤ) ∣ y := int_prime_dvd_sq hq (by rw [← hQ9_sq]; exact hq_Q9)
    have hq2_Q9 : (q : ℤ) ^ 2 ∣ Q9 := by
      rcases hq_y with ⟨y1, hy1⟩; exact ⟨y1 ^ 2, by rw [hQ9_sq, hy1]; ring⟩
    have hq2_S : (q : ℤ) ^ 2 ∣ 3 * F * Gp + 2 * aD :=
      hQ9_tr2 (q : ℤ) ⟨D1, hD1⟩ ⟨G1, hG1⟩ hcop96 hq2_Q9
    have hq3_Nst : (q : ℤ) ^ 3 ∣ C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 := by
      rcases hq2_Q9 with ⟨kQ, hkQ⟩
      have hDQ : (q : ℤ) ^ 3 ∣ D * Q9 := ⟨D1 * kQ, by rw [hD1, hkQ]; ring⟩
      have h4 : (q : ℤ) ^ 4 ∣ C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 - D * Q9 := by
        rw [hid4]; refine ⟨8 * D1 ^ 2 * G1 ^ 2 * (9 * F ^ 2 * z ^ 2 - D * Gp), ?_⟩; rw [hD1, hG1]; ring
      rcases hDQ with ⟨k1, hk1⟩; rcases h4 with ⟨k4, hk4⟩
      exact ⟨k1 + (q : ℤ) * k4, by linarith⟩
    refine ⟨hq2_Q9, hq2_S, hq3_Nst, ?_⟩
    intro hF_pos hGp_pos hFo hGo hlo hhi
    have hq_pos : (0 : ℤ) < (q : ℤ) := by have := hq.pos; omega
    have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 := pow_pos hq_pos 2
    have hFG_pos : 0 < F * Gp := mul_pos hF_pos hGp_pos
    exact bound_of_dvd_window hq2_pos (hS_ne_of hF_pos hGp_pos hFo hGo)
      (by linarith) (by linarith) hq2_S
  · intro q k D0 s hq hD_odd hq_nD0 hqGp hcopC hcop32 hDnD_sq
    have hq_nD : (q : ℤ) ∣ nD := odd_pow_mul_sq_forces_dvd hq k hq_nD0 (by rw [← hD_odd]; exact hDnD_sq)
    have hqD : (q : ℤ) ∣ D := ⟨(q : ℤ) ^ (2 * k) * D0, by rw [hD_odd]; ring⟩
    rcases hqD with ⟨D1, hD1⟩
    rcases hqGp with ⟨G1, hG1⟩
    have hq_aD : (q : ℤ) ∣ aD := by
      have hdiff1 : (q : ℤ) ∣ C ^ 2 * nD - 32 * F ^ 3 * z ^ 4 * aD := by
        refine ⟨D1 * (D * Gp ^ 3 + 8 * z ^ 2 * aD * (3 * F * Gp + 2 * aD)) + G1 * (48 * F ^ 4 * z ^ 4), ?_⟩
        rw [hnD, hD1, hG1]; ring
      rcases hq_nD with ⟨kn, hkn⟩; rcases hdiff1 with ⟨k1, hk1⟩
      exact coprimoZ_dvd_of_dvd_mul hcop32 ⟨C ^ 2 * kn - k1, by rw [hkn] at hk1; linarith⟩
    have _hcopC2 : CoprimoZ (q : ℤ) (C ^ 2) := coprimoZ_pow2_right hcopC
    refine ⟨hq_nD, hq_aD, ?_⟩
    intro hq2_nD
    have hq2_S : (q : ℤ) ^ 2 ∣ 3 * F * Gp + 2 * aD :=
      hnD_tr2 (q : ℤ) ⟨D1, hD1⟩ ⟨G1, hG1⟩ hcop32 hq2_nD
    refine ⟨hq2_S, ?_⟩
    intro hF_pos hGp_pos hFo hGo hlo hhi
    have hq_pos : (0 : ℤ) < (q : ℤ) := by have := hq.pos; omega
    have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 := pow_pos hq_pos 2
    have hFG_pos : 0 < F * Gp := mul_pos hF_pos hGp_pos
    exact bound_of_dvd_window hq2_pos (hS_ne_of hF_pos hGp_pos hFo hGo)
      (by linarith) (by linarith) hq2_S
  · intro hF_pos hD_pos hGp_pos hFo hGo h849 hwin
    have hS_ne := hS_ne_of hF_pos hGp_pos hFo hGo
    have hFG_pos : 0 < F * Gp := mul_pos hF_pos hGp_pos
    have hS_bnd : -11 * F * Gp < 3 * F * Gp + 2 * aD ∧ 3 * F * Gp + 2 * aD < 11 * F * Gp := by
      rcases hwin with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · constructor <;> linarith
      · constructor <;> linarith
    have hF4_lt : F ^ 4 < 4 * D * Gp := by
      have hexp : (F ^ 2 + 1) ^ 2 = F ^ 4 + 2 * F ^ 2 + 1 := by ring
      have hF2_nn : 0 ≤ F ^ 2 := sq_nonneg F
      linarith
    have hF2_pos : 0 < F ^ 2 := pow_pos hF_pos 2
    constructor
    · intro hGpD hcase
      have hdivS : Gp ^ 2 ∣ 3 * F * Gp + 2 * aD := by
        rcases hcase with ⟨hc96, hQ2⟩ | ⟨hc32, hn2⟩
        · exact hQ9_tr2 Gp hGpD ⟨1, by ring⟩ hc96 hQ2
        · exact hnD_tr2 Gp hGpD ⟨1, by ring⟩ hc32 hn2
      have hGp2_pos : 0 < Gp ^ 2 := pow_pos hGp_pos 2
      have hGp2_lt : Gp ^ 2 < 11 * F * Gp :=
        bound_of_dvd_window hGp2_pos hS_ne (by linarith [hS_bnd.1]) hS_bnd.2 hdivS
      have hGp_lt : Gp < 11 * F := by
        have hrew : Gp * Gp < (11 * F) * Gp := by
          have h1 : Gp * Gp = Gp ^ 2 := by ring
          rw [h1]; exact hGp2_lt
        exact lt_of_mul_lt_mul_right hrew (le_of_lt hGp_pos)
      have hF2Gp : F ^ 2 * Gp < 484 * D := by
        have h11F_pos : 0 < 11 * F := by omega
        have hGp2_sq : Gp ^ 2 < (11 * F) ^ 2 := by
          calc Gp ^ 2 = Gp * Gp := by ring
            _ < (11 * F) * Gp := mul_lt_mul_of_pos_right hGp_lt hGp_pos
            _ < (11 * F) * (11 * F) := mul_lt_mul_of_pos_left hGp_lt h11F_pos
            _ = (11 * F) ^ 2 := by ring
        have h4D_pos : 0 < 4 * D := by omega
        have hF4Gp : F ^ 4 * Gp < (484 * D) * F ^ 2 := by
          calc F ^ 4 * Gp < (4 * D * Gp) * Gp := mul_lt_mul_of_pos_right hF4_lt hGp_pos
            _ = (4 * D) * Gp ^ 2 := by ring
            _ < (4 * D) * (11 * F) ^ 2 := mul_lt_mul_of_pos_left hGp2_sq h4D_pos
            _ = (484 * D) * F ^ 2 := by ring
        have hrew : (F ^ 2 * Gp) * F ^ 2 < (484 * D) * F ^ 2 := by
          have h1 : (F ^ 2 * Gp) * F ^ 2 = F ^ 4 * Gp := by ring
          rw [h1]; exact hF4Gp
        exact lt_of_mul_lt_mul_right hrew (le_of_lt hF2_pos)
      have hGp3 : Gp ^ 3 < 58564 * D := by
        have h11F_pos : 0 < 11 * F := by omega
        have hGp2_sq : Gp ^ 2 < (11 * F) ^ 2 := by
          calc Gp ^ 2 = Gp * Gp := by ring
            _ < (11 * F) * Gp := mul_lt_mul_of_pos_right hGp_lt hGp_pos
            _ < (11 * F) * (11 * F) := mul_lt_mul_of_pos_left hGp_lt h11F_pos
            _ = (11 * F) ^ 2 := by ring
        calc Gp ^ 3 = Gp ^ 2 * Gp := by ring
          _ < (11 * F) ^ 2 * Gp := mul_lt_mul_of_pos_right hGp2_sq hGp_pos
          _ = 121 * (F ^ 2 * Gp) := by ring
          _ < 121 * (484 * D) := mul_lt_mul_of_pos_left hF2Gp (by omega)
          _ = 58564 * D := by ring
      exact ⟨hF2Gp, hGp3⟩
    · intro hDGp hcase
      have hdivS : D ^ 2 ∣ 3 * F * Gp + 2 * aD := by
        rcases hcase with ⟨hc96, hQ2⟩ | ⟨hc32, hn2⟩
        · exact hQ9_tr2 D ⟨1, by ring⟩ hDGp hc96 hQ2
        · exact hnD_tr2 D ⟨1, by ring⟩ hDGp hc32 hn2
      have hD2_pos : 0 < D ^ 2 := pow_pos hD_pos 2
      have hD2_lt : D ^ 2 < 11 * F * Gp :=
        bound_of_dvd_window hD2_pos hS_ne (by linarith [hS_bnd.1]) hS_bnd.2 hdivS
      have h11FG_pos : 0 < 11 * F * Gp := mul_pos (mul_pos (by omega) hF_pos) hGp_pos
      have hD4_lt : D ^ 4 < (11 * F * Gp) ^ 2 := by
        calc D ^ 4 = D ^ 2 * D ^ 2 := by ring
          _ < (11 * F * Gp) * D ^ 2 := mul_lt_mul_of_pos_right hD2_lt hD2_pos
          _ < (11 * F * Gp) * (11 * F * Gp) := mul_lt_mul_of_pos_left hD2_lt h11FG_pos
          _ = (11 * F * Gp) ^ 2 := by ring
      have hF2D3 : F ^ 2 * D ^ 3 < 484 * Gp ^ 3 := by
        have hD3_pos : 0 < D ^ 3 := pow_pos hD_pos 3
        have h4Gp_pos : 0 < 4 * Gp := by omega
        have hstep : F ^ 4 * D ^ 3 < (484 * Gp ^ 3) * F ^ 2 := by
          calc F ^ 4 * D ^ 3 < (4 * D * Gp) * D ^ 3 := mul_lt_mul_of_pos_right hF4_lt hD3_pos
            _ = (4 * Gp) * D ^ 4 := by ring
            _ < (4 * Gp) * (11 * F * Gp) ^ 2 := mul_lt_mul_of_pos_left hD4_lt h4Gp_pos
            _ = (484 * Gp ^ 3) * F ^ 2 := by ring
        have hrew : (F ^ 2 * D ^ 3) * F ^ 2 < (484 * Gp ^ 3) * F ^ 2 := by
          have h1 : (F ^ 2 * D ^ 3) * F ^ 2 = F ^ 4 * D ^ 3 := by ring
          rw [h1]; exact hstep
        exact lt_of_mul_lt_mul_right hrew (le_of_lt hF2_pos)
      have hD7 : D ^ 7 < 58564 * Gp ^ 5 := by
        have hD3_pos : 0 < D ^ 3 := pow_pos hD_pos 3
        have h121Gp2 : 0 < 121 * Gp ^ 2 := mul_pos (by omega) (pow_pos hGp_pos 2)
        calc D ^ 7 = D ^ 4 * D ^ 3 := by ring
          _ < (11 * F * Gp) ^ 2 * D ^ 3 := mul_lt_mul_of_pos_right hD4_lt hD3_pos
          _ = (121 * Gp ^ 2) * (F ^ 2 * D ^ 3) := by ring
          _ < (121 * Gp ^ 2) * (484 * Gp ^ 3) := mul_lt_mul_of_pos_left hF2D3 h121Gp2
          _ = 58564 * Gp ^ 5 := by ring
      exact ⟨hF2D3, hD7⟩

#print axioms acoplamiento_orden4_Nst_cuadrado_Q9_y_nD_impar_c2

end CuadradosMagicos3x3.Nivel3.Seccion8_138
