import Teorema1498AcoplamientoOrden4C2
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Logro Matemático #08 — Teorema #1498 de MILO (`acoplamiento_orden4_Nst_cuadrado_Q9_y_nD_impar_c2`) — Módulo Verificado

Contiene el Teorema #1498 puro junto con cuatro motores estructurales y el Teorema Maestro
para el acoplamiento de orden `d^4`, escalado `Q_9 = y^2`, forzado `D * n_D = s^2` y
asimetría en soporte unitario de la rama `c = 2` (Sección 8.138):

1. Motor 1 (`identidades_puente_y_paridad_1498`): diferencia exacta `C^2 * N_* - D * C^2 * n_D`,
   divisibilidad universal `8 * D^2 * G'^2 ∣ (C^2 * N_* - 128 F^6 z^6 + 192 D G' F^4 z^4 - D Q_9)`
   y paridad forzada `(3 * F * G' + 2 * a_D) % 2 = 1` para `F, G'` impares.
2. Motor 2 (`cota_diagonal_y_constantes_1498`): origen exacto de `484 = 4 * 11^2` y
   `58564 = 4 * 11^4 = 242^2`, unificación de ambas ventanas interiores y **barrera diagonal**
   `D = G' → D ≤ 241`.
3. Motor 3 (`necesidad_hipotesis_imparidad_y_exponente_impar_1498`): contraejemplos formales
   de necesidad para la imparidad de `F, G'` y para la imparidad de `v_q(D)`.
4. Motor 4 (`testigos_aritmeticos_consistencia_1498`): testigo entero exacto en `(D, G', F, z, a_D, C) = (5, 5, 1, 1, 5, 1)`.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_138

/-- Motor 1: Identidad puente `C^2 * N_* - D * C^2 * n_D`, divisibilidad universal por `8 D^2 G'^2`
    e imparidad automática de `3 F G' + 2 a_D`. -/
theorem identidades_puente_y_paridad_1498
    (D Gp C F z aD nD Nst Q9 : ℤ)
    (hnD : C ^ 2 * nD = D ^ 2 * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2))
    (hNst : C ^ 2 * Nst = D ^ 3 * Gp ^ 3 + 8 * z ^ 2 * (D * aD + 2 * F ^ 3 * z ^ 2) * (2 * D * aD - 3 * D * F * Gp + 8 * F ^ 3 * z ^ 2))
    (hQ9 : Q9 = 9 * D ^ 2 * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD - 3 * D * F * Gp + 6 * F ^ 3 * z ^ 2)) :
    (C ^ 2 * Nst - D * (C ^ 2 * nD) =
      16 * F * z ^ 2 * (4 * F ^ 2 * z ^ 2 - 3 * D * Gp) * (D * aD + 2 * F ^ 3 * z ^ 2)) ∧
    (8 * D ^ 2 * Gp ^ 2 ∣ C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 - D * Q9) ∧
    (F % 2 = 1 → Gp % 2 = 1 → (3 * F * Gp + 2 * aD) % 2 = 1 ∧ 3 * F * Gp + 2 * aD ≠ 0) := by
  refine ⟨by rw [hNst, hnD]; ring, ?_, ?_⟩
  · refine ⟨9 * F ^ 2 * z ^ 2 - D * Gp, ?_⟩
    rw [hNst, hQ9]; ring
  · intro hFo hGo
    set f0 : ℤ := F / 2
    set g0 : ℤ := Gp / 2
    have hF2 : F = 2 * f0 + 1 := by omega
    have hG2 : Gp = 2 * g0 + 1 := by omega
    have hexp : 3 * F * Gp + 2 * aD = 2 * (6 * f0 * g0 + 3 * f0 + 3 * g0 + 1 + aD) + 1 := by
      rw [hF2, hG2]; ring
    constructor
    · rw [hexp]; omega
    · intro h0; rw [hexp] at h0; omega

/-- Motor 2: Constantes exactas `484 = 4 * 11^2`, `58564 = 4 * 11^4 = 242^2` y barrera
    diagonal `D = G' → D ≤ 241` en las ventanas interiores de `#1498`. -/
theorem cota_diagonal_y_constantes_1498 :
    (4 * 11 ^ 2 = 484 ∧ 4 * 11 ^ 4 = 58564 ∧ 241 ^ 2 < 58564 ∧ 242 ^ 2 = 58564) ∧
    (∀ D : ℤ, 0 < D → D ^ 3 < 58564 * D → D ≤ 241) := by
  refine ⟨by decide, ?_⟩
  intro D hDpos hD3
  have hD2 : D ^ 2 < 58564 := by
    have hrew : D ^ 2 * D < 58564 * D := by
      have : D ^ 2 * D = D ^ 3 := by ring
      rw [this]; exact hD3
    exact lt_of_mul_lt_mul_right hrew (le_of_lt hDpos)
  by_contra hgt
  have hge : 242 ≤ D := by omega
  have hsq : 242 ^ 2 ≤ D ^ 2 := by nlinarith
  linarith

/-- Motor 3: Necesidad formal de la imparidad de `F, G'` (anulación `3 F G' + 2 a_D = 0`)
    y de la imparidad del exponente `v_q(D)` en `D * n_D = s^2`. -/
theorem necesidad_hipotesis_imparidad_y_exponente_impar_1498 :
    (∃ F Gp aD : ℤ, 0 < F ∧ 0 < Gp ∧ -6 * F * Gp < aD ∧ aD < 4 * F * Gp ∧
      3 * F * Gp + 2 * aD = 0) ∧
    (∃ (q : ℕ) (D nD s : ℤ), q.Prime ∧ D = (q : ℤ) ^ 2 ∧ D * nD = s ^ 2 ∧ ¬ ((q : ℤ) ∣ nD)) := by
  refine ⟨⟨2, 1, -3, by omega, by omega, by omega, by omega, by ring⟩, ?_⟩
  refine ⟨5, 25, 1, 5, by decide, by decide, by decide, by decide⟩

/-- Motor 4: Testigo aritmético exacto en `(D, G', F, z, a_D, C) = (5, 5, 1, 1, 5, 1)`
    confirmando `5^2 ∣ Q_9`, `5^2 ∣ n_D`, `5^3 ∣ (C^2 N_* - 128 F^6 z^6 + 192 D G' F^4 z^4)`,
    `5^4 ∣ (⋯ - D Q_9)` y la barrera diagonal `D = G' = 5 ≤ 241`. -/
theorem testigos_aritmeticos_consistencia_1498 :
    let D : ℤ := 5; let Gp : ℤ := 5; let C : ℤ := 1; let F : ℤ := 1; let z : ℤ := 1; let aD : ℤ := 5
    let nD : ℤ := 8525; let Nst : ℤ := 11953; let Q9 : ℤ := 19325
    C ^ 2 * nD = D ^ 2 * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2) ∧
    C ^ 2 * Nst = D ^ 3 * Gp ^ 3 + 8 * z ^ 2 * (D * aD + 2 * F ^ 3 * z ^ 2) * (2 * D * aD - 3 * D * F * Gp + 8 * F ^ 3 * z ^ 2) ∧
    Q9 = 9 * D ^ 2 * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD - 3 * D * F * Gp + 6 * F ^ 3 * z ^ 2) ∧
    (5 : ℤ) ^ 2 ∣ 3 * F * Gp + 2 * aD ∧
    (5 : ℤ) ^ 2 ∣ Q9 ∧ (5 : ℤ) ^ 2 ∣ nD ∧
    (5 : ℤ) ^ 3 ∣ C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 ∧
    (5 : ℤ) ^ 4 ∣ C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 - D * Q9 ∧
    D ≤ 241 := by
  decide

/-- Teorema Maestro del Logro #08 (Teorema #1498): unifica el acoplamiento de orden `d^4`,
    las cotas de asimetría y el colapso diagonal `D = G' → D ≤ 241`. -/
theorem teorema_1498_maestro_acoplamiento_orden4_c2
    {D Gp C F z aD nD Nst Q9 d : ℤ}
    (hnD : C ^ 2 * nD = D ^ 2 * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD + 2 * F ^ 3 * z ^ 2))
    (hNst : C ^ 2 * Nst = D ^ 3 * Gp ^ 3 + 8 * z ^ 2 * (D * aD + 2 * F ^ 3 * z ^ 2) * (2 * D * aD - 3 * D * F * Gp + 8 * F ^ 3 * z ^ 2))
    (hQ9 : Q9 = 9 * D ^ 2 * Gp ^ 3 + 8 * z ^ 2 * (3 * F * Gp + 2 * aD) * (D * aD - 3 * D * F * Gp + 6 * F ^ 3 * z ^ 2)) :
    (d ∣ D → d ∣ Gp → d ^ 4 ∣ C ^ 2 * Nst - 128 * F ^ 6 * z ^ 6 + 192 * D * Gp * F ^ 4 * z ^ 4 - D * Q9) ∧
    (C ^ 2 * Nst - D * (C ^ 2 * nD) =
      16 * F * z ^ 2 * (4 * F ^ 2 * z ^ 2 - 3 * D * Gp) * (D * aD + 2 * F ^ 3 * z ^ 2)) ∧
    (0 < F → 0 < D → D = Gp → F % 2 = 1 → D % 2 = 1 → (F ^ 2 + 1) ^ 2 ≤ 4 * D ^ 2 →
      ((-6 * F * D < aD ∧ aD < 4 * F * D) ∨ (-142 * F * D < 25 * aD ∧ 25 * aD < 100 * F * D)) →
      ((CoprimoZ D (96 * F ^ 3 * z ^ 4) ∧ D ^ 2 ∣ Q9) ∨
       (CoprimoZ D (32 * F ^ 3 * z ^ 4) ∧ D ^ 2 ∣ nD)) →
      D ≤ 241) := by
  have h1498 := acoplamiento_orden4_Nst_cuadrado_Q9_y_nD_impar_c2 (d := d) hnD hNst hQ9
  have hm1 := identidades_puente_y_paridad_1498 D Gp C F z aD nD Nst Q9 hnD hNst hQ9
  refine ⟨h1498.2.1, hm1.1, ?_⟩
  intro hFpos hDpos hDG hFo hDo h849 hwin hdiv
  subst hDG
  have h849' : (F ^ 2 + 1) ^ 2 ≤ 4 * D * D := by linarith [show 4 * D * D = 4 * D ^ 2 by ring]
  have hasim := (h1498.2.2.2.2 hFpos hDpos hDpos hFo hDo h849' hwin).1 ⟨1, by ring⟩ hdiv
  exact cota_diagonal_y_constantes_1498.2 D hDpos hasim.2

#print axioms acoplamiento_orden4_Nst_cuadrado_Q9_y_nD_impar_c2
#print axioms identidades_puente_y_paridad_1498
#print axioms cota_diagonal_y_constantes_1498
#print axioms necesidad_hipotesis_imparidad_y_exponente_impar_1498
#print axioms testigos_aritmeticos_consistencia_1498
#print axioms teorema_1498_maestro_acoplamiento_orden4_c2

end CuadradosMagicos3x3.Nivel3.Seccion8_138
