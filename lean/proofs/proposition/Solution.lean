import Target

open Matrix Finset

abbrev HBit := Fin 2
abbrev HW (n : ℕ) := Fin n → HBit
abbrev HJ (n : ℕ) := HW n × HW n
abbrev HM (ι : Type) := Matrix ι ι ℂ

variable {n m : ℕ}

noncomputable def hAlpha := 5 / Real.sqrt 29
noncomputable def hTheta := Real.pi / 4

noncomputable def hAmp (x z : HBit) : ℂ :=
  if x = z then (if x = 0 then (hAlpha : ℂ) else (Real.sqrt (1-hAlpha^2) : ℂ)) else 0

noncomputable def hShared (p : HJ n) := ∏ i, hAmp (p.1 i) (p.2 i)

noncomputable def hWin (p : HBit × HBit) : ℂ :=
  if p.1 = p.2 then (if p.1 = 0 then (Real.cos hTheta : ℂ) else (Real.sin hTheta : ℂ)) else 0

noncomputable def hP (b : HBit) : HM (HBit × HBit) :=
  if b = 1 then vecMulVec hWin (star hWin) else 1 - vecMulVec hWin (star hWin)

def hWt (a : HW n) := (Finset.univ.filter (fun i => a i = 1)).card

noncomputable def hT (a : HW n) : HM (HJ n) :=
  Matrix.of fun p q => ∏ i, hP (a i) (p.1 i, p.2 i) (q.1 i, q.2 i)

noncomputable def hL (K : HM (HW n)) := Matrix.kronecker K (1 : HM (HW n))

noncomputable def hOut (K : Fin m → HM (HW n)) :=
  ∑ l, hL (K l) * vecMulVec hShared (star hShared) * (hL (K l))ᴴ

def hTP (K : Fin m → HM (HW n)) := ∑ l, (K l)ᴴ * K l = 1

def hCan (n k : ℕ) := ∃ (m : ℕ) (K : Fin m → HM (HW n)), hTP K ∧
  Matrix.trace ((∑ a ∈ Finset.univ.filter (fun a : HW n => k ≤ hWt a), hT a) * hOut K) = 1

lemma hWin_norm : star hWin ⬝ᵥ hWin = 1 := by
  norm_num [dotProduct, hWin, hTheta, Real.sin_pi_div_four, Real.cos_pi_div_four,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  have h : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]
  linear_combination h / 2

lemma hP_sq (b : HBit) : (hP b)ᴴ * hP b = hP b := by
  let P := vecMulVec hWin (star hWin)
  have h : Pᴴ = P := by simp [P]
  have g : P * P = P := by simp [P, Matrix.vecMulVec_mul_vecMulVec, hWin_norm]
  change (if b = 1 then P else 1-P)ᴴ * _ = _
  unfold hP
  split
  · exact (show Pᴴ * P = P by rw [h,g])
  · change (1-P)ᴴ * (1-P) = 1-P
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h, sub_mul, one_mul, mul_sub, g]
    simp

lemma hTotal : ∑ a : HW n, hT a = 1 := by
  ext p q
  have h (u v : HBit × HBit) : ∑ b, hP b u v = if u = v then 1 else 0 := by
    simp [Fin.sum_univ_two, hP, Matrix.one_apply]
  simp only [Matrix.sum_apply, hT, Matrix.of_apply, Matrix.one_apply]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => HBit)
    (fun i b => hP b (p.1 i,p.2 i) (q.1 i,q.2 i))]
  simp only [h, Fintype.prod_boole]
  simp [Prod.ext_iff, funext_iff, forall_and]

lemma hT_sq (a : HW n) : (hT a)ᴴ * hT a = hT a := by
  ext p q
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => HBit) (fun _ => HBit)
  rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  have h (i : Fin n) : ∑ r : HBit × HBit,
      star (hP (a i) r (p.1 i,p.2 i)) * hP (a i) r (q.1 i,q.2 i) =
      hP (a i) (p.1 i,p.2 i) (q.1 i,q.2 i) := by
    change ((hP (a i))ᴴ * hP (a i)) _ _ = _
    rw [hP_sq]
  simp only [Matrix.conjTranspose_apply, hT, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  change (∑ r : Fin n → HBit × HBit, ∏ i, star (hP (a i) (r i) (p.1 i,p.2 i)) *
    hP (a i) (r i) (q.1 i,q.2 i)) = _
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => HBit × HBit) (fun i r =>
    star (hP (a i) r (p.1 i,p.2 i)) * hP (a i) r (q.1 i,q.2 i))]
  simp only [h]

noncomputable def hDigit (b : HBit) : ℝ := if b = 0 then 5 else 2
noncomputable def hVal (x : HW n) : ℝ := ∏ i, hDigit (x i)
noncomputable def hScale (n : ℕ) := (Real.sqrt 29)^n

lemma hAmp_eq (x z : HBit) :
    hAmp x z = if x = z then ((hDigit x / Real.sqrt 29 : ℝ) : ℂ) else 0 := by
  have hs : Real.sqrt (1-hAlpha^2) = 2/Real.sqrt 29 := by
    rw [Real.sqrt_eq_iff_eq_sq (by
      unfold hAlpha
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29)]
      norm_num) (by positivity)]
    unfold hAlpha
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29)]
    norm_num
  simp only [hAmp, hs, hDigit, ite_div, apply_ite Complex.ofReal]
  split_ifs <;> simp [hAlpha]

lemma hShared_eq (x z : HW n) : hShared (x,z) =
    if x = z then ((hVal z / hScale n : ℝ) : ℂ) else 0 := by
  simp only [hShared, hAmp_eq, Fintype.prod_ite_zero, ← funext_iff,
    ← Complex.ofReal_prod, Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  split
  next h => subst z; rfl
  next => rfl

lemma hMass : hShared (n := n) ⬝ᵥ star hShared = 1 := by
  have hg (b : HBit) : hAmp b b * star (hAmp b b) =
      (↑((hDigit b)^2 / 29 : ℝ) : ℂ) := by
    rw [hAmp_eq, ite_eq_left rfl, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← sq, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29)]
  have hs : ∑ b, hAmp b b * star (hAmp b b) = 1 := by
    simp only [Fin.sum_univ_two, hg]
    norm_num [hDigit]
  have hv (x z : HW n) : hShared (x,z) * star (hShared (x,z)) =
      if x = z then ∏ i, hAmp (x i) (x i) * star (hAmp (x i) (x i)) else 0 := by
    split
    next h => subst z; simp only [hShared, star_prod, prod_mul_distrib]
    next h => simp [hShared_eq, h]
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, hv, Fintype.sum_ite_eq]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => HBit) (fun _ b => hAmp b b * star (hAmp b b))]
  simp only [hs, Finset.prod_const_one]

lemma hL_apply (A : HM (HW n)) (i j r s : HW n) :
    hL A (i,j) (r,s) = if j = s then A i r else 0 := by
  change A i r * (1 : HM (HW n)) j s = _
  simp [Matrix.one_apply]

lemma hLift_tp {K : Fin m → HM (HW n)} (ht : hTP K) :
    ∑ l, (hL (K l))ᴴ * hL (K l) = 1 := by
  ext ⟨i,j⟩ ⟨r,s⟩
  have h := congrArg (fun M : HM (HW n) => M i r) (show ∑ l, (K l)ᴴ * K l = 1 from ht)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, hL_apply, Matrix.one_apply]
  by_cases e : j = s
  · subst s
    simpa [apply_ite, ite_mul, mul_ite] using h
  · simp [e, Ne.symm e, apply_ite, ite_mul]

lemma hTrace {K : Fin m → HM (HW n)} (ht : hTP K) : (hOut K).trace = 1 := by
  have h (l : Fin m) : (hL (K l) * vecMulVec hShared (star hShared) * (hL (K l))ᴴ).trace =
      ((hL (K l))ᴴ * hL (K l) * vecMulVec hShared (star hShared)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [hOut, Matrix.trace_sum, h]
  simp only [← Matrix.trace_sum, ← Matrix.sum_mul, hLift_tp ht,
    Matrix.one_mul, Matrix.trace_vecMulVec, hMass]

noncomputable def hVec (K : HM (HW n)) : HJ n → ℂ := hL K *ᵥ hShared

lemma hVec_eq (K : HM (HW n)) (y x : HW n) :
    hVec K (y,x) = K y x * ((hVal x / hScale n : ℝ) : ℂ) := by
  simp [hVec, hL, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, hShared_eq]

lemma hTraceVec {ι : Type} [Fintype ι] (T : HM ι) (ht : Tᴴ * T = T) (v : ι → ℂ) :
    (T * vecMulVec v (star v)).trace = ↑(∑ p, Complex.normSq ((T *ᵥ v) p)) := by
  have h : (T *ᵥ v) ⬝ᵥ star (T *ᵥ v) = (T *ᵥ v) ⬝ᵥ star v := by
    conv => lhs; rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, ht, dotProduct_comm]
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, ← h]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

lemma hProb (K : Fin m → HM (HW n)) (a : HW n) :
    (hT a * hOut K).trace = ↑(∑ l, ∑ p, Complex.normSq ((hT a *ᵥ hVec (K l)) p)) := by
  have h (l : Fin m) :
      hL (K l) * vecMulVec hShared (star hShared) * (hL (K l))ᴴ =
      vecMulVec (hVec (K l)) (star (hVec (K l))) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    rfl
  simp only [hOut, h, Matrix.mul_sum, Matrix.trace_sum, hTraceVec _ (hT_sq a),
    Complex.ofReal_sum]

lemma hCriterion (k : ℕ) {K : Fin m → HM (HW n)} (ht : hTP K) :
    Matrix.trace ((∑ a ∈ Finset.univ.filter (fun a : HW n => k ≤ hWt a), hT a) * hOut K) = 1 ↔
    ∀ a : HW n, hWt a < k → ∀ l, hT a *ᵥ hVec (K l) = 0 := by
  let s := Finset.univ.filter (fun a : HW n => k ≤ hWt a)
  let t := Finset.univ.filter (fun a : HW n => ¬ k ≤ hWt a)
  have h : ((∑ a ∈ s, hT a) * hOut K).trace + ((∑ a ∈ t, hT a) * hOut K).trace = 1 := by
    rw [← Matrix.trace_add, ← add_mul, Finset.sum_filter_add_sum_filter_not, hTotal, one_mul,
      hTrace ht]
  have he : ((∑ a ∈ s, hT a) * hOut K).trace = 1 ↔
      ((∑ a ∈ t, hT a) * hOut K).trace = 0 := by
    constructor <;> intro h' <;> linear_combination h - h'
  rw [he, Matrix.sum_mul, Matrix.trace_sum]
  simp only [hProb, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Complex.normSq_nonneg _), Finset.mem_univ, forall_const, Complex.normSq_eq_zero,
    t, Finset.mem_filter, true_and, not_le, funext_iff, Pi.zero_apply]

-- Testing the all-loss projection on a row with retained word zero gives
-- a column relation for every Kraus operator, including non-diagonal ones.
noncomputable def hD (p q : HBit × HBit) : ℂ :=
  if p.1 = p.2 ∧ q.1 = q.2 then 1/2 else 0

lemma hP_entry (b : HBit) (p q : HBit × HBit) :
    hP b p q = if b = 1 then hD p q else (if p = q then 1 else 0) - hD p q := by
  have e : hWin p * star (hWin q) = hD p q := by
    have h : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * star ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1/2 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, div_pow,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    simp only [hWin, hTheta, Real.cos_pi_div_four, Real.sin_pi_div_four, ite_self, hD]
    split_ifs <;> first | exact h | simp_all
  unfold hP
  split <;> simp only [vecMulVec_apply, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply, e]

noncomputable def hWeight (y : HBit) : ℂ := if y = 0 then 1/2 else 1
noncomputable def hSign (y x : HBit) : ℂ :=
  if x = 0 then 1 else if y = 0 then -1 else 0

lemma hP_row (y z x : HBit) :
    hP 0 (y,0) (z,x) = if z = y+x then hWeight y * hSign y x else 0 := by
  fin_cases y <;> fin_cases z <;> fin_cases x <;>
    norm_num [hP_entry, hD, hWeight, hSign]

noncomputable def hCoef (y x : HW n) := ∏ i, hSign (y i) (x i)

lemma hT_row (y z x : HW n) :
    hT 0 (y,0) (z,x) = if z = y+x then (∏ i, hWeight (y i)) * hCoef y x else 0 := by
  simp only [hT, Matrix.of_apply, Pi.zero_apply, hP_row, Fintype.prod_ite_zero, prod_mul_distrib,
    hCoef, funext_iff, Pi.add_apply]

lemma hScale_ne (n : ℕ) : (hScale n : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (by unfold hScale; positivity)

lemma hRelation (A : HM (HW n)) (h : hT 0 *ᵥ hVec A = 0) (y : HW n) :
    ∑ x, hCoef y x * A (y+x) x * (hVal x : ℂ) = 0 := by
  have g := congrFun h (y,0)
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply, hT_row] at g
  rw [Finset.sum_comm] at g
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq', hVec_eq, Complex.ofReal_div,
    ← mul_div_assoc, ← Finset.sum_div] at g
  have hw : (∏ i, hWeight (y i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    unfold hWeight; split <;> norm_num
  apply (mul_eq_zero.mp (show (∏ i, hWeight (y i)) *
    ∑ x, hCoef y x * A (y+x) x * (hVal x : ℂ) = 0 from ?_)).resolve_left hw
  rw [Finset.mul_sum]
  convert (div_eq_zero_iff.mp g).resolve_right (hScale_ne n) using 1
  simp only [mul_assoc]

lemma hColumn {K : Fin m → HM (HW n)} (ht : hTP K) (x : HW n) :
    ∑ l, ∑ y, ‖K l y x‖^2 = 1 := by
  have h := congrArg (fun M : HM (HW n) => M x x) (show ∑ l, (K l)ᴴ * K l = 1 from ht)
  apply Complex.ofReal_injective
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    ite_true] at h
  simpa only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj,
    Complex.star_def, mul_comm, Complex.ofReal_one] using h

lemma hVal_nonneg (x : HW n) : 0 ≤ hVal x := by
  apply Finset.prod_nonneg
  intro i _
  unfold hDigit
  split <;> norm_num

lemma hPerRow (A : HM (HW n)) (h : hT 0 *ᵥ hVec A = 0) (y : HW n) :
    5^n * ‖A y 0‖^2 ≤ ∑ x ∈ Finset.univ.erase (0 : HW n),
      hVal x * ((‖A y 0‖^2 + ‖A (y+x) x‖^2)/2) := by
  have g := hRelation A h y
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : HW n))] at g
  have hh := congrArg norm (eq_neg_of_add_eq_zero_left g)
  have hz : hCoef y 0 = 1 := by simp [hCoef, hSign]
  have hv : hVal (0 : HW n) = 5^n := by simp [hVal, hDigit]
  rw [norm_neg, hz, hv, add_zero, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (by positivity : 0 ≤ (5:ℝ)^n)] at hh
  rw [show 5^n * ‖A y 0‖^2 = ‖A y 0‖ * 5^n * ‖A y 0‖ by ring, hh]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have hc : ‖hCoef y x‖ ≤ 1 := by
    rw [hCoef, norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _
    unfold hSign
    split_ifs <;> simp
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hVal_nonneg _)]
  calc
    _ ≤ 1 * ‖A (y+x) x‖ * hVal x * ‖A y 0‖ := by have := hVal_nonneg x; gcongr
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left
        (show ‖A (y+x) x‖ * ‖A y 0‖ ≤ (‖A y 0‖^2 + ‖A (y+x) x‖^2)/2 by
          nlinarith [sq_nonneg (‖A (y+x) x‖ - ‖A y 0‖)]) (hVal_nonneg x) using 1
      ring

lemma hNecessary (h : hCan n 1) : 2 * (5:ℝ)^n ≤ 7^n := by
  obtain ⟨m,K,ht,hh⟩ := h
  have hg := (hCriterion 1 ht).mp hh (0 : HW n) (by simp [hWt])
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun y _ => hPerRow (K l) (hg l) y))
  have hs (l : Fin m) (x : HW n) : ∑ y, ‖K l (y+x) x‖^2 = ∑ y, ‖K l y x‖^2 :=
    Equiv.sum_comp (Equiv.addRight x) (fun z => ‖K l z x‖^2)
  conv at hsum =>
    rhs
    arg 2
    ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin m))
    (t := Finset.univ.erase (0 : HW n))] at hsum
  simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hs,
    hColumn ht, mul_one] at hsum
  have hv : (∑ x : HW n, hVal x) = 7^n := by
    unfold hVal
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => HBit) (fun _ => hDigit)]
    norm_num [Fin.sum_univ_two, hDigit]
  norm_num at hsum
  rw [hv, show hVal (0 : HW n) = 5^n by simp [hVal, hDigit]] at hsum
  linarith

lemma hNoSplit : ¬ ∃ b : Fin 2 → ℕ, ∑ i, b i = 5 ∧ ∀ i, 0 < b i ∧ hCan (b i) 1 := by
  rintro ⟨b,hs,h⟩
  have large (i : Fin 2) : 3 ≤ b i := by
    obtain ⟨hp,hc⟩ := h i
    have hi := hNecessary hc
    by_contra hn
    interval_cases b i <;> norm_num at hi
  rw [Fin.sum_univ_two] at hs
  have := large 0
  have := large 1
  omega

-- The branches depend only on Hamming weight. The table includes the
-- alternating sign from the all-loss vector, removed in hDiag below.
def hTable (l : Fin 3) (j : ℕ) : ℝ :=
  match j with
  | 0 => ![-328,7672,2072] l
  | 1 => ![-448,-2848,-1088] l
  | 2 => 500
  | 3 => ![-200,200,-200] l
  | 4 => ![-80,-80,80] l
  | _ => -32

noncomputable def hMix (l : Fin 3) : ℝ :=
  ![374180067,82341738,78326195] l / 534848000

lemma hMix_pos (l : Fin 3) : 0 ≤ hMix l := by
  fin_cases l <;> norm_num [hMix]

lemma hTable_sq (j : ℕ) (hj : j ≤ 5) :
    ∑ l, hMix l * hTable l j ^ 2 = ((2:ℝ)^j * 5^(5-j))^2 := by
  interval_cases j <;> norm_num [hMix, hTable, Fin.sum_univ_succ]

lemma hWt_le (x : HW n) : hWt x ≤ n := by
  simpa [hWt] using Finset.card_filter_le Finset.univ (fun i => x i = 1)

lemma hVal_eq (x : HW n) : hVal x = 2^(hWt x) * 5^(n-hWt x) := by
  have h (i : Fin n) : hDigit (x i) = if x i = 1 then 2 else 5 := by
    unfold hDigit
    generalize x i = b
    fin_cases b <;> norm_num
  simp only [hVal, h, Finset.prod_ite, Finset.prod_const, hWt]
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i => x i = 1)
  rw [card_univ, Fintype.card_fin] at he
  congr 2
  omega

lemma hVal_pos (x : HW n) : 0 < hVal x := by rw [hVal_eq]; positivity

noncomputable def hDiag (l : Fin 3) (x : HW 5) :=
  Real.sqrt (hMix l) * ((-1:ℝ)^(hWt x) * hTable l (hWt x)) / hVal x

noncomputable def hK (l : Fin 3) : HM (HW 5) :=
  Matrix.diagonal fun x => (hDiag l x : ℂ)

lemma hDiag_sq (x : HW 5) : ∑ l, hDiag l x ^ 2 = 1 := by
  have h (l : Fin 3) :
      hDiag l x ^ 2 = hMix l * hTable l (hWt x) ^ 2 / hVal x ^ 2 := by
    rw [hDiag, div_pow, mul_pow, mul_pow, Real.sq_sqrt (hMix_pos l),
      ← pow_mul, mul_comm (hWt x) 2, pow_mul (-1:ℝ) 2]
    norm_num
  simp only [h, ← Finset.sum_div, hTable_sq _ (hWt_le x), ← hVal_eq x]
  exact div_self (by have := hVal_pos x; positivity)

lemma hK_tp : hTP hK := by
  unfold hTP
  ext x y
  by_cases e : x = y
  · subst y
    have h := congrArg Complex.ofReal (hDiag_sq x)
    simpa [hK, Matrix.sum_apply, Matrix.mul_apply, Matrix.diagonal_apply, sq] using h
  · simp [hK, Matrix.sum_apply, e]

noncomputable def hBitSign (a x : HBit) : ℂ := if a = 1 ∧ x = 1 then -1 else 1

noncomputable def hChar (a x : HW n) := ∏ i, hBitSign (a i) (x i)

noncomputable def hMoment (a : HW n) (f : ℕ → ℂ) := ∑ x, hChar a x * f (hWt x)

noncomputable def hPlus (f : ℕ → ℂ) (j : ℕ) := f j + f (j+1)
noncomputable def hMinus (f : ℕ → ℂ) (j : ℕ) := f j - f (j+1)

noncomputable def hBin : ℕ → (ℕ → ℂ) → ℂ
  | 0, f => f 0
  | n+1, f => hBin n (hPlus f)

def hTail (a : HW (n+1)) : HW n := fun i => a i.succ

lemma hWt_succ (a : HW (n+1)) :
    hWt a = hWt (hTail a) + if a 0 = 1 then 1 else 0 := by
  simp only [hWt, Finset.card_filter, hTail, Fin.sum_univ_succ]
  rw [add_comm]
  simp
  rfl

lemma hWt_cons (b : HBit) (x : HW n) :
    hWt (Fin.cons b x) = hWt x + if b = 1 then 1 else 0 := by
  rw [hWt_succ, Fin.cons_zero, show hTail (Fin.cons b x) = x by funext i; simp [hTail]]

lemma hChar_cons (a : HW (n+1)) (b : HBit) (x : HW n) :
    hChar a (Fin.cons b x) = hBitSign (a 0) b * hChar (hTail a) x := by
  unfold hChar
  rw [Fin.prod_univ_succ]
  simp [hTail]

lemma hMoment_succ (a : HW (n+1)) (f : ℕ → ℂ) :
    hMoment a f = hMoment (hTail a) (if a 0 = 1 then hMinus f else hPlus f) := by
  unfold hMoment
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => HBit))
    (fun x => hChar a x * f (hWt x)), Fintype.sum_prod_type, Fin.sum_univ_two]
  change (∑ x : HW n, hChar a (Fin.cons 0 x) * f (hWt (Fin.cons 0 x))) +
    (∑ x : HW n, hChar a (Fin.cons 1 x) * f (hWt (Fin.cons 1 x))) = _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : a 0 = 1 <;> simp [hChar_cons, hWt_cons, hBitSign, h, hPlus, hMinus] <;> ring

lemma hMoment_zero (a : HW n) (ha : hWt a = 0) (f : ℕ → ℂ) :
    hMoment a f = hBin n f := by
  induction n generalizing f with
  | zero => simp [hMoment, hBin, hWt, hChar]
  | succ n ih =>
    rw [hWt_succ] at ha
    have h : a 0 ≠ 1 := by split at ha <;> simp_all
    rw [hMoment_succ, ite_eq_right h, hBin, ih (hTail a) (by omega)]

lemma hMoment_one (a : HW (n+1)) (ha : hWt a = 1) (f : ℕ → ℂ) :
    hMoment a f = hBin n (hMinus f) := by
  induction n generalizing f with
  | zero =>
    rw [hWt_succ] at ha
    have hz : hWt (hTail a) = 0 := by simp [hWt]
    have h : a 0 = 1 := by by_contra e; simp [hz,e] at ha
    rw [hMoment_succ, ite_eq_left h, hMoment_zero _ hz]
  | succ n ih =>
    rw [hWt_succ] at ha
    rw [hMoment_succ]
    split
    next h =>
      rw [ite_eq_left h] at ha
      exact hMoment_zero _ (by omega) _
    next h =>
      rw [ite_eq_right h] at ha
      rw [ih (hTail a) (by omega), hBin]
      congr 1
      funext j
      unfold hPlus hMinus
      ring

lemma hTable_zero (l : Fin 3) : hBin 5 (fun j => (hTable l j : ℂ)) = 0 := by
  fin_cases l <;> norm_num [hBin, hPlus, hTable]

lemma hTable_one (l : Fin 3) : hBin 4 (hMinus fun j => (hTable l j : ℂ)) = 0 := by
  fin_cases l <;> norm_num [hBin, hPlus, hMinus, hTable]

lemma hCancel (l : Fin 3) (a : HW 5) (ha : hWt a < 2) :
    hMoment a (fun j => (hTable l j : ℂ)) = 0 := by
  rcases (show hWt a = 0 ∨ hWt a = 1 by omega) with h|h
  · rw [hMoment_zero a h, hTable_zero]
  · rw [hMoment_one (n := 4) a h, hTable_one]

lemma hP_diag (b : HBit) (p : HBit × HBit) (x : HBit) :
    hP b p (x,x) * (if x = 1 then (-1:ℂ) else 1) = hP b p (0,0) * hBitSign b x := by
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases b <;>
    norm_num [hP_entry, hD, hBitSign]

lemma hT_diag (a : HW n) (p : HJ n) (x : HW n) :
    hT a p (x,x) * (-1 : ℂ)^(hWt x) = hT a p (0,0) * hChar a x := by
  have hs : (-1 : ℂ)^(hWt x) = ∏ i, if x i = 1 then (-1 : ℂ) else 1 := by
    simp [Finset.prod_ite, hWt]
  simp only [hs, hT, Matrix.of_apply, hChar, Pi.zero_apply, ← Finset.prod_mul_distrib, hP_diag]

lemma hBranch (l : Fin 3) (x : HW 5) :
    hVec (hK l) (x,x) = (-1:ℂ)^(hWt x) * (hTable l (hWt x) : ℂ) *
      ((Real.sqrt (hMix l) : ℂ) / (hScale 5 : ℂ)) := by
  rw [hVec_eq, hK, Matrix.diagonal_apply_eq, hDiag]
  push_cast
  have hv : (hVal x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hVal_pos x).ne'
  have hs := hScale_ne 5
  field_simp

lemma hVanish (a : HW 5) (ha : hWt a < 2) (l : Fin 3) :
    hT a *ᵥ hVec (hK l) = 0 := by
  funext p
  change ∑ r : HJ 5, hT a p r * hVec (hK l) r = 0
  rw [Fintype.sum_prod_type]
  have hg (y : HW 5) :
      ∑ x, hT a p (y,x) * hVec (hK l) (y,x) = hT a p (y,y) * hVec (hK l) (y,y) := by
    apply Finset.sum_eq_single_of_mem y (Finset.mem_univ _)
    intro x _ h
    simp [hVec_eq, hK, Ne.symm h]
  simp only [hg, hBranch]
  let s := (Real.sqrt (hMix l) : ℂ) / (hScale 5 : ℂ)
  calc
    _ = hT a p (0,0) * hMoment a (fun j => (hTable l j : ℂ)) * s := by
      rw [hMoment, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_assoc, ← mul_assoc, hT_diag]
      unfold s
      ring
    _ = 0 := by rw [hCancel l a ha]; ring

lemma hJoint : hCan 5 2 :=
  ⟨3, hK, hK_tp, (hCriterion 2 hK_tp).mpr hVanish⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hp : 0 < hAlpha := by unfold hAlpha; positivity
  have hu : hAlpha ≤ 1 := by
    unfold hAlpha
    rw [div_le_iff₀ (by positivity), one_mul]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have ht : 0 ≤ hTheta := by unfold hTheta; positivity
  have ht' : hTheta < 2 * Real.pi := by unfold hTheta; linarith [Real.pi_pos]
  exact hNoSplit ((h 5 2 (by decide) (by decide) hAlpha hTheta hp hu ht ht').mp hJoint)
