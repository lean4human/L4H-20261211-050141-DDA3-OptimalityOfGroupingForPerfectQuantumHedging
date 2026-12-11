import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ), 1 < k → 2 * k ≤ n → ∀ (α θ : ℝ),
    0 < α → α ≤ 1 → 0 ≤ θ → θ < 2 * Real.pi →
    let CanGuarantee (n k : ℕ) : Prop :=
      let Word := Fin n → Fin 2
      let Joint := Word × Word
      let sharedAmp (x z : Fin 2) : ℂ :=
        if x = z then (if x = 0 then (α : ℂ) else (Real.sqrt (1 - α ^ 2) : ℂ)) else 0
      let sharedVec (p : Joint) : ℂ :=
        Finset.univ.prod (fun i => sharedAmp (p.1 i) (p.2 i))
      let winVec (p : Fin 2 × Fin 2) : ℂ :=
        if p.1 = p.2 then
          (if p.1 = 0 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ))
        else 0
      let winProj := Matrix.vecMulVec winVec (star winVec)
      let outcomeProj (b : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        if b = 1 then winProj else 1 - winProj
      let winsAtLeast : Matrix Joint Joint ℂ :=
        (Finset.univ.filter (fun a : Word =>
          k ≤ (Finset.univ.filter (fun i : Fin n => a i = 1)).card)).sum
          (fun a => Matrix.of (fun p q : Joint =>
            Finset.univ.prod (fun i =>
              outcomeProj (a i) (p.1 i, p.2 i) (q.1 i, q.2 i))))
      let ρ := Matrix.vecMulVec sharedVec (star sharedVec)
      ∃ (m : ℕ) (K : Fin m → Matrix Word Word ℂ),
          let L (l : Fin m) := Matrix.kronecker (K l) (1 : Matrix Word Word ℂ)
          (Finset.univ.sum (fun l : Fin m => Matrix.conjTranspose (K l) * K l)) = 1 ∧
            Matrix.trace
              (winsAtLeast * Finset.univ.sum (fun l : Fin m =>
                L l * ρ * Matrix.conjTranspose (L l))) = 1
    CanGuarantee n k ↔
      ∃ blockSize : Fin k → ℕ,
        Finset.univ.sum blockSize = n ∧
          ∀ i : Fin k, 0 < blockSize i ∧ CanGuarantee (blockSize i) 1
