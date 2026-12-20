import Target

-- Part 1: Matrix exponential helpers

private lemma hasDerivAt_mat_exp_entry {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (a b : α) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) a b)
      ((NormedSpace.exp (t • A) * A) a b) t := by
  let _ : NormedRing (Matrix α α ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix α α ℝ) := Matrix.linftyOpNormedAlgebra
  let L : Matrix α α ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  let CL : Matrix α α ℝ →L[ℝ] ℝ := { L with cont := hL }
  exact CL.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

private lemma hasDerivAt_mat_exp_entry_left {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (a b : α) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) a b)
      ((A * NormedSpace.exp (t • A)) a b) t := by
  have hcomm : Commute (t • A) A := by
    simp [Commute, SemiconjBy]
  have heq : NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) :=
    hcomm.exp_left
  simpa [heq] using hasDerivAt_mat_exp_entry A a b t

private lemma hasDerivAt_mat_exp_neg_entry {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (a b : α) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • A) a b)
      (-((NormedSpace.exp ((-t) • A) * A) a b)) t := by
  have h := hasDerivAt_mat_exp_entry (-A) a b t
  have hfn : (fun u : ℝ => NormedSpace.exp (u • (-A)) a b) =
      (fun u : ℝ => NormedSpace.exp ((-u) • A) a b) := by
    funext u
    rw [smul_neg, ← neg_smul]
  rw [hfn, smul_neg, ← neg_smul, mul_neg] at h
  exact h

private lemma hasDerivAt_mat_exp_neg_entry_left {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (a b : α) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • A) a b)
      (-((A * NormedSpace.exp ((-t) • A)) a b)) t := by
  have h := hasDerivAt_mat_exp_entry_left (-A) a b t
  have hfn : (fun u : ℝ => NormedSpace.exp (u • (-A)) a b) =
      (fun u : ℝ => NormedSpace.exp ((-u) • A) a b) := by
    funext u
    rw [smul_neg, ← neg_smul]
  rw [hfn, smul_neg, ← neg_smul, neg_mul] at h
  exact h

private lemma mat_exp_mul_neg {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  ext i j
  let g : ℝ → ℝ := fun s => (NormedSpace.exp (s • A) * NormedSpace.exp ((-s) • A)) i j
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt g
        (∑ k : α, ((NormedSpace.exp (s • A) * A) i k * NormedSpace.exp ((-s) • A) k j +
          NormedSpace.exp (s • A) i k * (-((A * NormedSpace.exp ((-s) • A)) k j)))) s :=
      HasDerivAt.fun_sum fun k _ =>
        (hasDerivAt_mat_exp_entry A i k s).fun_mul (hasDerivAt_mat_exp_neg_entry_left A k j s)
    have h0 : (∑ k : α, ((NormedSpace.exp (s • A) * A) i k * NormedSpace.exp ((-s) • A) k j +
          NormedSpace.exp (s • A) i k * (-((A * NormedSpace.exp ((-s) • A)) k j)))) = 0 := by
      rw [Finset.sum_add_distrib]
      have hL : (∑ k : α, (NormedSpace.exp (s • A) * A) i k * NormedSpace.exp ((-s) • A) k j) =
          (NormedSpace.exp (s • A) * A * NormedSpace.exp ((-s) • A)) i j := rfl
      have hR : (∑ k : α, NormedSpace.exp (s • A) i k * (-((A * NormedSpace.exp ((-s) • A)) k j))) =
          -((NormedSpace.exp (s • A) * A * NormedSpace.exp ((-s) • A)) i j) := by
        simp only [mul_neg, Finset.sum_neg_distrib]
        congr 1
        rw [Matrix.mul_assoc]
        rfl
      rw [hL, hR, add_neg_cancel]
    rwa [h0] at h1
  have hgt := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simpa [g] using hgt

private lemma mat_exp_neg_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
  simpa using mat_exp_mul_neg A (-t)

private lemma mat_exp_intertwine {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (Q : Matrix α β ℝ)
    (hAQ : A * Q = Q * B) (t : ℝ) :
    NormedSpace.exp (t • A) * Q = Q * NormedSpace.exp (t • B) := by
  have hconst : ∀ i j,
      (NormedSpace.exp (t • A) * Q * NormedSpace.exp ((-t) • B)) i j = Q i j := by
    intro i j
    let g : ℝ → ℝ := fun s =>
      (NormedSpace.exp (s • A) * Q * NormedSpace.exp ((-s) • B)) i j
    have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have h1 : ∀ k : β, HasDerivAt
          (fun u => (NormedSpace.exp (u • A) * Q) i k)
          ((NormedSpace.exp (s • A) * (A * Q)) i k) s := by
        intro k
        have hsum : HasDerivAt
            (fun u => ∑ r : α, NormedSpace.exp (u • A) i r * Q r k)
            (∑ r : α, (NormedSpace.exp (s • A) * A) i r * Q r k) s :=
          HasDerivAt.fun_sum fun r _ =>
            (hasDerivAt_mat_exp_entry A i r s).mul_const (Q r k)
        have hrhs : (∑ r : α, (NormedSpace.exp (s • A) * A) i r * Q r k) =
            (NormedSpace.exp (s • A) * (A * Q)) i k := by
          rw [← Matrix.mul_assoc]
          rfl
        rwa [hrhs] at hsum
      have h2 : HasDerivAt g
          (∑ k : β,
            ((NormedSpace.exp (s • A) * (A * Q)) i k * NormedSpace.exp ((-s) • B) k j +
              (NormedSpace.exp (s • A) * Q) i k *
                (-((B * NormedSpace.exp ((-s) • B)) k j)))) s :=
        HasDerivAt.fun_sum fun k _ =>
          (h1 k).fun_mul (hasDerivAt_mat_exp_neg_entry_left B k j s)
      have hzero : (∑ k : β,
            ((NormedSpace.exp (s • A) * (A * Q)) i k * NormedSpace.exp ((-s) • B) k j +
              (NormedSpace.exp (s • A) * Q) i k *
                (-((B * NormedSpace.exp ((-s) • B)) k j)))) = 0 := by
        rw [hAQ, Finset.sum_add_distrib]
        have hL : (∑ k : β, (NormedSpace.exp (s • A) * (Q * B)) i k *
            NormedSpace.exp ((-s) • B) k j) =
            (NormedSpace.exp (s • A) * Q * B * NormedSpace.exp ((-s) • B)) i j := by
          rw [← Matrix.mul_assoc (NormedSpace.exp (s • A)) Q B]
          rfl
        have hR : (∑ k : β, (NormedSpace.exp (s • A) * Q) i k *
            (-((B * NormedSpace.exp ((-s) • B)) k j))) =
            -((NormedSpace.exp (s • A) * Q * B * NormedSpace.exp ((-s) • B)) i j) := by
          simp only [mul_neg, Finset.sum_neg_distrib]
          congr 1
          rw [Matrix.mul_assoc (NormedSpace.exp (s • A) * Q) B (NormedSpace.exp ((-s) • B))]
          rfl
        rw [hL, hR, add_neg_cancel]
      rwa [hzero] at h2
    have hdiff : Differentiable ℝ g := fun s => (hg_deriv s).differentiableAt
    have hder : ∀ s, deriv g s = 0 := fun s => (hg_deriv s).deriv
    have hgt := is_const_of_deriv_eq_zero hdiff hder t 0
    simpa [g] using hgt
  have hmat : NormedSpace.exp (t • A) * Q * NormedSpace.exp ((-t) • B) = Q := by
    ext i j
    exact hconst i j
  calc
    NormedSpace.exp (t • A) * Q
        = NormedSpace.exp (t • A) * Q * (NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B)) := by
          rw [mat_exp_neg_mul, Matrix.mul_one]
    _ = (NormedSpace.exp (t • A) * Q * NormedSpace.exp ((-t) • B)) * NormedSpace.exp (t • B) := by
          simp [Matrix.mul_assoc]
    _ = Q * NormedSpace.exp (t • B) := by rw [hmat]

private lemma mat_exp_skew_entry_abs_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (hskew : B.transpose = -B) (t : ℝ) (i j : α) :
    |NormedSpace.exp (t • B) i j| ≤ 1 := by
  have horth : (NormedSpace.exp (t • B)).transpose * NormedSpace.exp (t • B) = 1 := by
    ext a b
    let g : ℝ → ℝ := fun s =>
      ((NormedSpace.exp (s • B)).transpose * NormedSpace.exp (s • B)) a b
    have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have h1 : HasDerivAt g
          (∑ k : α, ((B * NormedSpace.exp (s • B)) k a * NormedSpace.exp (s • B) k b +
            NormedSpace.exp (s • B) k a * (B * NormedSpace.exp (s • B)) k b)) s :=
        HasDerivAt.fun_sum fun k _ =>
          (hasDerivAt_mat_exp_entry_left B k a s).fun_mul (hasDerivAt_mat_exp_entry_left B k b s)
      have h0 : (∑ k : α, ((B * NormedSpace.exp (s • B)) k a * NormedSpace.exp (s • B) k b +
            NormedSpace.exp (s • B) k a * (B * NormedSpace.exp (s • B)) k b)) = 0 := by
        rw [Finset.sum_add_distrib]
        have hL : (∑ k : α, (B * NormedSpace.exp (s • B)) k a * NormedSpace.exp (s • B) k b) =
            ((NormedSpace.exp (s • B)).transpose * B.transpose * NormedSpace.exp (s • B)) a b := by
          have : (NormedSpace.exp (s • B)).transpose * B.transpose =
              (B * NormedSpace.exp (s • B)).transpose := (Matrix.transpose_mul B _).symm
          rw [this]
          rfl
        have hR : (∑ k : α, NormedSpace.exp (s • B) k a * (B * NormedSpace.exp (s • B)) k b) =
            ((NormedSpace.exp (s • B)).transpose * B * NormedSpace.exp (s • B)) a b := by
          rw [Matrix.mul_assoc]
          rfl
        rw [hL, hR, hskew, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_add_cancel]
      rwa [h0] at h1
    have hgt := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) t 0
    simpa [g] using hgt
  have hdiag : ∑ k : α, (NormedSpace.exp (t • B) k j) ^ 2 = 1 := by
    have h := congr_fun (congr_fun horth j) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
  have hle : (NormedSpace.exp (t • B) i j) ^ 2 ≤ 1 := by
    rw [← hdiag]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (NormedSpace.exp (t • B) k j)) (Finset.mem_univ i)
  have habs : |NormedSpace.exp (t • B) i j| ^ 2 ≤ 1 ^ 2 := by
    simpa [sq_abs] using hle
  nlinarith [abs_nonneg (NormedSpace.exp (t • B) i j)]

private lemma mat_exp_mulVec_zero {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (w : α → ℝ) (hw : B.mulVec w = 0) (t : ℝ) :
    (NormedSpace.exp (t • B)).mulVec w = w := by
  have hconst : ∀ i : α, (NormedSpace.exp (t • B)).mulVec w i = w i := by
    intro i
    let g : ℝ → ℝ := fun s => (NormedSpace.exp (s • B)).mulVec w i
    have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have h1 : HasDerivAt g (∑ j : α, (NormedSpace.exp (s • B) * B) i j * w j) s :=
        HasDerivAt.fun_sum fun j _ => (hasDerivAt_mat_exp_entry B i j s).mul_const (w j)
      have h0 : (∑ j : α, (NormedSpace.exp (s • B) * B) i j * w j) = 0 := by
        have : (∑ j : α, (NormedSpace.exp (s • B) * B) i j * w j) =
            (NormedSpace.exp (s • B) * B).mulVec w i := rfl
        rw [this, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero, Pi.zero_apply]
      rwa [h0] at h1
    have hgt := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) t 0
    simpa [g] using hgt
  funext i
  exact hconst i

private lemma mat_exp_mulVec_rot {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (w : α → ℝ) (ω : ℝ) (hω : ω ≠ 0)
    (hrot : B.mulVec (B.mulVec w) = (-(ω ^ 2)) • w) (t : ℝ) :
    (NormedSpace.exp (t • B)).mulVec w =
      Real.cos (ω * t) • w + (Real.sin (ω * t) / ω) • (B.mulVec w) := by
  let v : ℝ → α → ℝ := fun s =>
    Real.cos (ω * s) • w + (Real.sin (ω * s) / ω) • (B.mulVec w)
  have hv_deriv : ∀ (j : α) (s : ℝ),
      HasDerivAt (fun u => v u j) ((B.mulVec (v s)) j) s := by
    intro j s
    have hcos : HasDerivAt (fun u => Real.cos (ω * u)) (-(Real.sin (ω * s)) * ω) s := by
      have h := (Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
      simpa [Function.comp_def] using h
    have hsin : HasDerivAt (fun u => Real.sin (ω * u) / ω) (Real.cos (ω * s)) s := by
      have h := ((Real.hasDerivAt_sin (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)).div_const ω
      have : Real.cos (ω * s) * ω / ω = Real.cos (ω * s) := mul_div_cancel_right₀ _ hω
      simpa [Function.comp_def, this] using h
    have hsum : HasDerivAt (fun u => Real.cos (ω * u) * w j + (Real.sin (ω * u) / ω) * (B.mulVec w j))
        ((-(Real.sin (ω * s)) * ω) * w j + Real.cos (ω * s) * (B.mulVec w j)) s :=
      (hcos.mul_const (w j)).add (hsin.mul_const (B.mulVec w j))
    have hBv : (B.mulVec (v s)) j =
        (-(Real.sin (ω * s)) * ω) * w j + Real.cos (ω * s) * (B.mulVec w j) := by
      have h1 : B.mulVec (v s) =
          Real.cos (ω * s) • (B.mulVec w) + (Real.sin (ω * s) / ω) • (B.mulVec (B.mulVec w)) := by
        simp [v, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [h1, hrot]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hω]
      ring
    simpa [v, hBv] using hsum
  have hconst : ∀ i : α, (NormedSpace.exp ((-t) • B)).mulVec (v t) i = w i := by
    intro i
    let g : ℝ → ℝ := fun s => (NormedSpace.exp ((-s) • B)).mulVec (v s) i
    have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have h1 : HasDerivAt g
          (∑ j : α,
            (-((NormedSpace.exp ((-s) • B) * B) i j) * v s j +
              NormedSpace.exp ((-s) • B) i j * (B.mulVec (v s) j))) s :=
        HasDerivAt.fun_sum fun j _ =>
          (hasDerivAt_mat_exp_neg_entry B i j s).fun_mul (hv_deriv j s)
      have h0 : (∑ j : α,
            (-((NormedSpace.exp ((-s) • B) * B) i j) * v s j +
              NormedSpace.exp ((-s) • B) i j * (B.mulVec (v s) j))) = 0 := by
        rw [Finset.sum_add_distrib]
        have hL : (∑ j : α, -((NormedSpace.exp ((-s) • B) * B) i j) * v s j) =
            -((NormedSpace.exp ((-s) • B) * B).mulVec (v s) i) := by
          simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
        have hR : (∑ j : α, NormedSpace.exp ((-s) • B) i j * (B.mulVec (v s) j)) =
            (NormedSpace.exp ((-s) • B) * B).mulVec (v s) i := by
          rw [← Matrix.mulVec_mulVec]
          rfl
        rw [hL, hR, neg_add_cancel]
      rwa [h0] at h1
    have hgt := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) t 0
    simpa [g, v] using hgt
  have hvec : (NormedSpace.exp ((-t) • B)).mulVec (v t) = w := funext hconst
  calc
    (NormedSpace.exp (t • B)).mulVec w
        = (NormedSpace.exp (t • B)).mulVec ((NormedSpace.exp ((-t) • B)).mulVec (v t)) := by
          rw [hvec]
    _ = (NormedSpace.exp (t • B) * NormedSpace.exp ((-t) • B)).mulVec (v t) := by
          rw [Matrix.mulVec_mulVec]
    _ = v t := by rw [mat_exp_mul_neg, Matrix.one_mulVec]

private def cartSqMat {α : Type*} [DecidableEq α] (B : Matrix α α ℝ) :
    Matrix (α × α) (α × α) ℝ :=
  fun p q => (if p.2 = q.2 then B p.1 q.1 else 0) + (if p.1 = q.1 then B p.2 q.2 else 0)

private lemma mat_exp_cartesian_square {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (t : ℝ) (a b c d : α) :
    NormedSpace.exp (t • cartSqMat B) (a, b) (c, d) =
      NormedSpace.exp (t • B) a c * NormedSpace.exp (t • B) b d := by
  let U : ℝ → Matrix (α × α) (α × α) ℝ :=
    fun s p q => NormedSpace.exp (s • B) p.1 q.1 * NormedSpace.exp (s • B) p.2 q.2
  have hU_deriv : ∀ (p q : α × α) (s : ℝ),
      HasDerivAt (fun u => U u p q) ((cartSqMat B * U s) p q) s := by
    intro p q s
    have h1 := (hasDerivAt_mat_exp_entry_left B p.1 q.1 s).fun_mul
      (hasDerivAt_mat_exp_entry_left B p.2 q.2 s)
    have hrhs : (B * NormedSpace.exp (s • B)) p.1 q.1 * NormedSpace.exp (s • B) p.2 q.2 +
        NormedSpace.exp (s • B) p.1 q.1 * (B * NormedSpace.exp (s • B)) p.2 q.2 =
        (cartSqMat B * U s) p q := by
      have hmul : (cartSqMat B * U s) p q =
          (∑ x : α, ∑ y : α, (if p.2 = y then B p.1 x else 0) * U s (x, y) q) +
          (∑ x : α, ∑ y : α, (if p.1 = x then B p.2 y else 0) * U s (x, y) q) := by
        simp only [Matrix.mul_apply, cartSqMat, Fintype.sum_prod_type, add_mul,
          Finset.sum_add_distrib]
      rw [hmul]
      congr 1
      · simp only [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        simp [U, ite_mul, Finset.sum_ite_eq]
        ring
      · simp only [Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        simp [U, ite_mul, Finset.sum_ite_eq]
        ring
    rwa [hrhs] at h1
  have hconst : ∀ p q : α × α,
      (NormedSpace.exp ((-t) • cartSqMat B) * U t) p q = (1 : Matrix (α × α) (α × α) ℝ) p q := by
    intro p q
    let g : ℝ → ℝ := fun s => (NormedSpace.exp ((-s) • cartSqMat B) * U s) p q
    have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      have h1 : HasDerivAt g
          (∑ r : α × α,
            (-((NormedSpace.exp ((-s) • cartSqMat B) * cartSqMat B) p r) * U s r q +
              NormedSpace.exp ((-s) • cartSqMat B) p r * (cartSqMat B * U s) r q)) s :=
        HasDerivAt.fun_sum fun r _ =>
          (hasDerivAt_mat_exp_neg_entry (cartSqMat B) p r s).fun_mul (hU_deriv r q s)
      have h0 : (∑ r : α × α,
            (-((NormedSpace.exp ((-s) • cartSqMat B) * cartSqMat B) p r) * U s r q +
              NormedSpace.exp ((-s) • cartSqMat B) p r * (cartSqMat B * U s) r q)) = 0 := by
        rw [Finset.sum_add_distrib]
        have hL : (∑ r : α × α, -((NormedSpace.exp ((-s) • cartSqMat B) * cartSqMat B) p r) *
            U s r q) = -((NormedSpace.exp ((-s) • cartSqMat B) * cartSqMat B * U s) p q) := by
          simp [Matrix.mul_apply, Finset.sum_neg_distrib]
        have hR : (∑ r : α × α, NormedSpace.exp ((-s) • cartSqMat B) p r *
            (cartSqMat B * U s) r q) =
            (NormedSpace.exp ((-s) • cartSqMat B) * cartSqMat B * U s) p q := by
          rw [Matrix.mul_assoc]
          rfl
        rw [hL, hR, neg_add_cancel]
      rwa [h0] at h1
    have hgt := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) t 0
    have hg0 : g 0 = (1 : Matrix (α × α) (α × α) ℝ) p q := by
      have hU0 : U 0 = (1 : Matrix (α × α) (α × α) ℝ) := by
        ext a b
        simp only [U, zero_smul, NormedSpace.exp_zero, Matrix.one_apply, Prod.ext_iff]
        by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2]
      simp [g, hU0]
    change g t = (1 : Matrix (α × α) (α × α) ℝ) p q
    rw [hgt, hg0]
  have hmat : NormedSpace.exp ((-t) • cartSqMat B) * U t = 1 := by
    ext p q
    exact hconst p q
  have hEq : NormedSpace.exp (t • cartSqMat B) = U t := by
    calc
      NormedSpace.exp (t • cartSqMat B)
          = NormedSpace.exp (t • cartSqMat B) * (NormedSpace.exp ((-t) • cartSqMat B) * U t) := by
            rw [hmat, Matrix.mul_one]
      _ = (NormedSpace.exp (t • cartSqMat B) * NormedSpace.exp ((-t) • cartSqMat B)) * U t := by
            simp [Matrix.mul_assoc]
      _ = U t := by rw [mat_exp_mul_neg, Matrix.one_mul]
  exact congr_fun (congr_fun hEq (a, b)) (c, d)

private lemma mat_exp_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℝ) (t : ℝ) (x y : α) :
    NormedSpace.exp (t • Matrix.reindex e e A) (e x) (e y) = NormedSpace.exp (t • A) x y := by
  let Q : Matrix β α ℝ := Matrix.of fun b a => if b = e a then 1 else 0
  have hAQ : Matrix.reindex e e A * Q = Q * A := by
    ext b a
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL1 : (∑ c : β, Matrix.reindex e e A b c * Q c a) = A (e.symm b) a := by
      have : ∀ c : β, Matrix.reindex e e A b c * Q c a =
          if c = e a then Matrix.reindex e e A b c else 0 := by
        intro c; simp only [Q, Matrix.of_apply]; split_ifs <;> simp
      simp_rw [this]
      simp [Finset.sum_ite_eq', Matrix.reindex_apply, Matrix.submatrix_apply]
    have hR1 : (∑ c : α, Q b c * A c a) = A (e.symm b) a := by
      have : ∀ c : α, Q b c * A c a = if c = e.symm b then A c a else 0 := by
        intro c
        simp only [Q, Matrix.of_apply]
        by_cases hc : c = e.symm b
        · subst hc; simp
        · have hb : b ≠ e c := fun h => hc (by simp [h])
          simp [hc, hb]
      simp_rw [this]
      simp [Finset.sum_ite_eq']
    rw [hL1, hR1]
  have hinter := mat_exp_intertwine (Matrix.reindex e e A) A Q hAQ t
  have h := congr_fun (congr_fun hinter (e x)) y
  have hL : (NormedSpace.exp (t • Matrix.reindex e e A) * Q) (e x) y =
      NormedSpace.exp (t • Matrix.reindex e e A) (e x) (e y) := by
    rw [Matrix.mul_apply]
    have : ∀ b : β, NormedSpace.exp (t • Matrix.reindex e e A) (e x) b * Q b y =
        if b = e y then NormedSpace.exp (t • Matrix.reindex e e A) (e x) b else 0 := by
      intro b; simp only [Q, Matrix.of_apply]; split_ifs <;> simp
    simp_rw [this]
    simp [Finset.sum_ite_eq']
  have hR : (Q * NormedSpace.exp (t • A)) (e x) y = NormedSpace.exp (t • A) x y := by
    rw [Matrix.mul_apply]
    have : ∀ c : α, Q (e x) c * NormedSpace.exp (t • A) c y =
        if c = x then NormedSpace.exp (t • A) c y else 0 := by
      intro c
      simp only [Q, Matrix.of_apply]
      by_cases hc : c = x
      · subst hc; simp
      · have hne : e x ≠ e c := fun h => hc (e.injective h).symm
        simp [hc, hne]
    simp_rw [this]
    simp [Finset.sum_ite_eq']
  rw [hL, hR] at h
  exact h

-- Part 2: Explicit 8x8 integer skew-symmetric matrix B8 with 6-vertex PST orbit

private def B8Z : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j =>
    if i.1 < 6 ∧ j.1 < 6 then
      match (j.1 + 6 - i.1) % 6 with
      | 1 => 3
      | 2 => -1
      | 4 => 1
      | 5 => -3
      | _ => 0
    else if i.1 < 6 ∧ 6 ≤ j.1 then
      if i.1 % 2 = 0 then 3 else -3
    else if 6 ≤ i.1 ∧ j.1 < 6 then
      if j.1 % 2 = 0 then -3 else 3
    else 0

private def B8 : Matrix (Fin 8) (Fin 8) ℝ := fun i j => (B8Z i j : ℝ)

private lemma B8Z_diag (i : Fin 8) : B8Z i i = 0 := by
  fin_cases i <;> decide

private lemma B8Z_skew (i j : Fin 8) : B8Z j i = -B8Z i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma B8Z_vals (i j : Fin 8) :
    B8Z i j = 0 ∨ (B8Z i j).natAbs = 1 ∨ (B8Z i j).natAbs = 3 := by
  fin_cases i <;> fin_cases j <;> decide

private lemma B8_skew : B8.transpose = -B8 := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, B8]
  rw [B8Z_skew, Int.cast_neg]

private def w0Vec : Fin 8 → ℝ := fun i => if i.1 < 6 then 1 else 0
private def w1Vec : Fin 8 → ℝ := fun i =>
  match i.1 with
  | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | 5 => 1 | _ => 0
private def w2Vec : Fin 8 → ℝ := fun i =>
  match i.1 with
  | 0 => 2 | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => -1 | _ => 0
private def w3Vec : Fin 8 → ℝ := fun i =>
  if i.1 < 6 then (if i.1 % 2 = 0 then 1 else -1) else 0

private lemma B8_w0 : B8.mulVec w0Vec = 0 := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, B8, B8Z, w0Vec]

private lemma B8_w1_rot : B8.mulVec (B8.mulVec w1Vec) = (-((2 * Real.sqrt 3) ^ 2)) • w1Vec := by
  have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [hsq]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, B8, B8Z, w1Vec] <;> norm_num

private lemma B8_w2_rot : B8.mulVec (B8.mulVec w2Vec) = (-((4 * Real.sqrt 3) ^ 2)) • w2Vec := by
  have hsq : (4 * Real.sqrt 3) ^ 2 = 48 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [hsq]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, B8, B8Z, w2Vec] <;> norm_num

private lemma B8_w3_rot : B8.mulVec (B8.mulVec w3Vec) = (-((6 * Real.sqrt 3) ^ 2)) • w3Vec := by
  have hsq : (6 * Real.sqrt 3) ^ 2 = 108 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [hsq]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, B8, B8Z, w3Vec] <;> norm_num

private lemma e0_decomp :
    (fun i : Fin 8 => if i = 0 then (1 : ℝ) else 0) =
      (1 / 6 : ℝ) • w0Vec + (1 / 6 : ℝ) • w1Vec + (1 / 6 : ℝ) • w2Vec + (1 / 6 : ℝ) • w3Vec := by
  funext i
  fin_cases i <;> (simp [w0Vec, w1Vec, w2Vec, w3Vec]; try norm_num)

private lemma B8_exp_col0 (t : ℝ) (i : Fin 8) :
    NormedSpace.exp (t • B8) i 0 =
      (1 / 6 : ℝ) * (w0Vec i +
        (Real.cos (2 * Real.sqrt 3 * t) * w1Vec i +
          (Real.sin (2 * Real.sqrt 3 * t) / (2 * Real.sqrt 3)) * (B8.mulVec w1Vec i)) +
        (Real.cos (4 * Real.sqrt 3 * t) * w2Vec i +
          (Real.sin (4 * Real.sqrt 3 * t) / (4 * Real.sqrt 3)) * (B8.mulVec w2Vec i)) +
        (Real.cos (6 * Real.sqrt 3 * t) * w3Vec i +
          (Real.sin (6 * Real.sqrt 3 * t) / (6 * Real.sqrt 3)) * (B8.mulVec w3Vec i))) := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcol : NormedSpace.exp (t • B8) i 0 =
      (NormedSpace.exp (t • B8)).mulVec (fun j : Fin 8 => if j = 0 then (1 : ℝ) else 0) i := by
    simp [Matrix.mulVec, dotProduct]
  rw [hcol, e0_decomp]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [mat_exp_mulVec_zero B8 w0Vec B8_w0 t,
      mat_exp_mulVec_rot B8 w1Vec (2 * Real.sqrt 3) (by positivity) B8_w1_rot t,
      mat_exp_mulVec_rot B8 w2Vec (4 * Real.sqrt 3) (by positivity) B8_w2_rot t,
      mat_exp_mulVec_rot B8 w3Vec (6 * Real.sqrt 3) (by positivity) B8_w3_rot t]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma B8_mulVec_w1_eval : ∀ i : Fin 8,
    B8.mulVec w1Vec i = match i.1 with
      | 1 => -6 | 2 => -6 | 4 => 6 | 5 => 6 | _ => 0 := by
  intro i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, B8, B8Z, w1Vec] <;> norm_num

private lemma B8_mulVec_w2_eval : ∀ i : Fin 8,
    B8.mulVec w2Vec i = match i.1 with
      | 1 => -12 | 2 => 12 | 4 => -12 | 5 => 12 | _ => 0 := by
  intro i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, B8, B8Z, w2Vec] <;> norm_num

private lemma B8_mulVec_w3_eval : ∀ i : Fin 8,
    B8.mulVec w3Vec i = match i.1 with
      | 6 => -18 | 7 => -18 | _ => 0 := by
  intro i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, B8, B8Z, w3Vec] <;> norm_num

private lemma B8_pst_six (j : Fin 6) :
    ∃ t : ℝ, 0 < t ∧ NormedSpace.exp (t • B8) ⟨j.1, by omega⟩ 0 = 1 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcos2 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos4 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin4 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
  have hcos5 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
    have : 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hsin5 : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have : 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hcos8 : Real.cos (8 * Real.pi / 3) = -(1 / 2) := by
    have : 8 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi, hcos2]
  have hsin8 : Real.sin (8 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 8 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, hsin2]
  have hcos10 : Real.cos (10 * Real.pi / 3) = -(1 / 2) := by
    have : 10 * Real.pi / 3 = 4 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi, hcos4]
  have hsin10 : Real.sin (10 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have : 10 * Real.pi / 3 = 4 * Real.pi / 3 + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, hsin4]
  fin_cases j
  · refine ⟨6 * Real.pi / (6 * Real.sqrt 3), by positivity, ?_⟩
    rw [B8_exp_col0, B8_mulVec_w1_eval, B8_mulVec_w2_eval, B8_mulVec_w3_eval]
    have ha1 : 2 * Real.sqrt 3 * (6 * Real.pi / (6 * Real.sqrt 3)) = 2 * Real.pi := by
      field_simp [hs3ne]
    have ha2 : 4 * Real.sqrt 3 * (6 * Real.pi / (6 * Real.sqrt 3)) = 4 * Real.pi := by
      field_simp [hs3ne]
    have ha3 : 6 * Real.sqrt 3 * (6 * Real.pi / (6 * Real.sqrt 3)) = 6 * Real.pi := by
      field_simp [hs3ne]
    rw [ha1, ha2, ha3]
    have hc4 : Real.cos (4 * Real.pi) = 1 := by
      have : 4 * Real.pi = (2 : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_nat_mul_two_pi]
    have hc6 : Real.cos (6 * Real.pi) = 1 := by
      have : 6 * Real.pi = (3 : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_nat_mul_two_pi]
    simp [w0Vec, w1Vec, w2Vec, w3Vec, hc4, hc6]
    norm_num
  · refine ⟨5 * Real.pi / (6 * Real.sqrt 3), by positivity, ?_⟩
    rw [B8_exp_col0, B8_mulVec_w1_eval, B8_mulVec_w2_eval, B8_mulVec_w3_eval]
    have ha1 : 2 * Real.sqrt 3 * (5 * Real.pi / (6 * Real.sqrt 3)) = 5 * Real.pi / 3 := by
      field_simp [hs3ne]; ring
    have ha2 : 4 * Real.sqrt 3 * (5 * Real.pi / (6 * Real.sqrt 3)) = 10 * Real.pi / 3 := by
      field_simp [hs3ne]; ring
    have ha3 : 6 * Real.sqrt 3 * (5 * Real.pi / (6 * Real.sqrt 3)) = 5 * Real.pi := by
      field_simp [hs3ne]
    rw [ha1, ha2, ha3, hcos5, hsin5, hcos10, hsin10]
    have hc5 : Real.cos (5 * Real.pi) = -1 := by
      have : 5 * Real.pi = Real.pi + (2 : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    simp [w0Vec, w1Vec, w2Vec, w3Vec, hc5]
    field_simp [hs3ne]
    ring
  · refine ⟨4 * Real.pi / (6 * Real.sqrt 3), by positivity, ?_⟩
    rw [B8_exp_col0, B8_mulVec_w1_eval, B8_mulVec_w2_eval, B8_mulVec_w3_eval]
    have ha1 : 2 * Real.sqrt 3 * (4 * Real.pi / (6 * Real.sqrt 3)) = 4 * Real.pi / 3 := by
      field_simp [hs3ne]; ring
    have ha2 : 4 * Real.sqrt 3 * (4 * Real.pi / (6 * Real.sqrt 3)) = 8 * Real.pi / 3 := by
      field_simp [hs3ne]; ring
    have ha3 : 6 * Real.sqrt 3 * (4 * Real.pi / (6 * Real.sqrt 3)) = 4 * Real.pi := by
      field_simp [hs3ne]
    rw [ha1, ha2, ha3, hcos4, hsin4, hcos8, hsin8]
    have hc4 : Real.cos (4 * Real.pi) = 1 := by
      have : 4 * Real.pi = (2 : ℕ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_nat_mul_two_pi]
    simp [w0Vec, w1Vec, w2Vec, w3Vec, hc4]
    field_simp [hs3ne]
    ring
  · refine ⟨3 * Real.pi / (6 * Real.sqrt 3), by positivity, ?_⟩
    rw [B8_exp_col0, B8_mulVec_w1_eval, B8_mulVec_w2_eval, B8_mulVec_w3_eval]
    have ha1 : 2 * Real.sqrt 3 * (3 * Real.pi / (6 * Real.sqrt 3)) = Real.pi := by
      field_simp [hs3ne]; ring
    have ha2 : 4 * Real.sqrt 3 * (3 * Real.pi / (6 * Real.sqrt 3)) = 2 * Real.pi := by
      field_simp [hs3ne]; ring
    have ha3 : 6 * Real.sqrt 3 * (3 * Real.pi / (6 * Real.sqrt 3)) = 3 * Real.pi := by
      field_simp [hs3ne]
    rw [ha1, ha2, ha3]
    have hc3 : Real.cos (3 * Real.pi) = -1 := by
      have : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_pi]
    simp [w0Vec, w1Vec, w2Vec, w3Vec, hc3]
    norm_num
  · refine ⟨2 * Real.pi / (6 * Real.sqrt 3), by positivity, ?_⟩
    rw [B8_exp_col0, B8_mulVec_w1_eval, B8_mulVec_w2_eval, B8_mulVec_w3_eval]
    have ha1 : 2 * Real.sqrt 3 * (2 * Real.pi / (6 * Real.sqrt 3)) = 2 * Real.pi / 3 := by
      field_simp [hs3ne]; ring
    have ha2 : 4 * Real.sqrt 3 * (2 * Real.pi / (6 * Real.sqrt 3)) = 4 * Real.pi / 3 := by
      field_simp [hs3ne]; ring
    have ha3 : 6 * Real.sqrt 3 * (2 * Real.pi / (6 * Real.sqrt 3)) = 2 * Real.pi := by
      field_simp [hs3ne]
    rw [ha1, ha2, ha3, hcos2, hsin2, hcos4, hsin4]
    simp [w0Vec, w1Vec, w2Vec, w3Vec]
    field_simp [hs3ne]
    ring
  · refine ⟨1 * Real.pi / (6 * Real.sqrt 3), by positivity, ?_⟩
    rw [B8_exp_col0, B8_mulVec_w1_eval, B8_mulVec_w2_eval, B8_mulVec_w3_eval]
    have ha1 : 2 * Real.sqrt 3 * (1 * Real.pi / (6 * Real.sqrt 3)) = Real.pi / 3 := by
      field_simp [hs3ne]; ring
    have ha2 : 4 * Real.sqrt 3 * (1 * Real.pi / (6 * Real.sqrt 3)) = 2 * Real.pi / 3 := by
      field_simp [hs3ne]; ring
    have ha3 : 6 * Real.sqrt 3 * (1 * Real.pi / (6 * Real.sqrt 3)) = Real.pi := by
      field_simp [hs3ne]
    rw [ha1, ha2, ha3, Real.cos_pi_div_three, Real.sin_pi_div_three, hcos2, hsin2]
    simp [w0Vec, w1Vec, w2Vec, w3Vec]
    field_simp [hs3ne]
    ring

-- Part 3: Biregular bipartite blocks and equitable blow-up of cartSqMat B8 (r = 3)

private def biregEdge (m1 m2 d12 : ℕ) (i : Fin m1) (j : Fin m2) : Bool :=
  decide ((j.1 + m2 - (i.1 * d12) % m2) % m2 < d12)

private lemma biregEdge_row_card (m1 m2 d12 : ℕ) (hm2 : 0 < m2) (hd : d12 ≤ m2) (i : Fin m1) :
    (Finset.univ.filter fun j : Fin m2 => biregEdge m1 m2 d12 i j = true).card = d12 := by
  let shift : ℕ := (i.1 * d12) % m2
  have hshift : shift < m2 := Nat.mod_lt _ hm2
  let f : Fin m2 → Fin m2 := fun j => ⟨(j.1 + m2 - shift) % m2, Nat.mod_lt _ hm2⟩
  let g : Fin m2 → Fin m2 := fun k => ⟨(k.1 + shift) % m2, Nat.mod_lt _ hm2⟩
  have hfg : ∀ k : Fin m2, f (g k) = k := by
    intro k
    apply Fin.ext
    simp only [f, g]
    have h1 : ((k.1 + shift) % m2 + m2 - shift) % m2 = k.1 % m2 := by
      by_cases hle : k.1 + shift < m2
      · rw [Nat.mod_eq_of_lt hle]
        have : k.1 + shift + m2 - shift = k.1 + m2 := by omega
        rw [this, Nat.add_mod_right]
      · have hlt : k.1 + shift - m2 < m2 := by omega
        have hsub : (k.1 + shift) % m2 = k.1 + shift - m2 := by
          rw [Nat.mod_eq_sub_mod (by omega : m2 ≤ k.1 + shift), Nat.mod_eq_of_lt hlt]
        rw [hsub]
        have : k.1 + shift - m2 + m2 - shift = k.1 := by omega
        rw [this]
    rw [h1, Nat.mod_eq_of_lt k.2]
  have hgf : ∀ j : Fin m2, g (f j) = j := by
    intro j
    apply Fin.ext
    simp only [f, g]
    by_cases hle : shift ≤ j.1
    · have h1 : (j.1 + m2 - shift) % m2 = j.1 - shift := by
        have : j.1 + m2 - shift = (j.1 - shift) + m2 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : j.1 - shift + shift = j.1 := by omega
      rw [this, Nat.mod_eq_of_lt j.2]
    · have h1 : (j.1 + m2 - shift) % m2 = j.1 + m2 - shift :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : j.1 + m2 - shift + shift = j.1 + m2 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  let e : Fin m2 ≃ Fin m2 := ⟨f, g, hgf, hfg⟩
  have hcard : (Finset.univ.filter fun j : Fin m2 => (e j).1 < d12).card =
      (Finset.univ.filter fun k : Fin m2 => k.1 < d12).card := by
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j1 _ j2 _ h; exact e.injective h
    · intro k hk
      refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      simpa using hk
  have hfin : (Finset.univ.filter fun k : Fin m2 => k.1 < d12).card = d12 := by
    have hbij : (Finset.univ.filter fun k : Fin m2 => k.1 < d12).card =
        (Finset.univ : Finset (Fin d12)).card := by
      refine Finset.card_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k1 _ k2 _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro k _
        refine ⟨⟨k.1, lt_of_lt_of_le k.2 hd⟩, ?_, by ext; rfl⟩
        simp [k.2]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  simpa [biregEdge, e, f, shift] using hcard.trans hfin

private lemma biregEdge_iff_exists (m1 m2 d12 : ℕ) (hm2 : 0 < m2) (hd : d12 ≤ m2)
    (i : Fin m1) (j : Fin m2) :
    biregEdge m1 m2 d12 i j = true ↔ ∃ k : Fin d12, (i.1 * d12 + k.1) % m2 = j.1 := by
  simp only [biregEdge, decide_eq_true_eq]
  set s := (i.1 * d12) % m2
  have hs : s < m2 := Nat.mod_lt _ hm2
  constructor
  · intro hlt
    refine ⟨⟨(j.1 + m2 - s) % m2, hlt⟩, ?_⟩
    rw [Nat.add_mod, Nat.mod_mod]
    have h1 : (s + (j.1 + m2 - s) % m2) % m2 = j.1 % m2 := by
      by_cases hle : s ≤ j.1
      · have h2 : (j.1 + m2 - s) % m2 = j.1 - s := by
          have : j.1 + m2 - s = (j.1 - s) + m2 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2]
        have : s + (j.1 - s) = j.1 := by omega
        rw [this]
      · have h2 : (j.1 + m2 - s) % m2 = j.1 + m2 - s := Nat.mod_eq_of_lt (by omega)
        rw [h2]
        have : s + (j.1 + m2 - s) = j.1 + m2 := by omega
        rw [this, Nat.add_mod_right]
    rw [h1, Nat.mod_eq_of_lt j.2]
  · rintro ⟨k, hk⟩
    have hklt : k.1 < m2 := lt_of_lt_of_le k.2 hd
    have hj : j.1 = (s + k.1) % m2 := by
      rw [← hk]
      simp [s, Nat.add_mod]
    rw [hj]
    by_cases hsum : s + k.1 < m2
    · rw [Nat.mod_eq_of_lt hsum]
      have : s + k.1 + m2 - s = k.1 + m2 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hklt]
      exact k.2
    · have hlt : s + k.1 - m2 < m2 := by omega
      have hsub : (s + k.1) % m2 = s + k.1 - m2 := by
        rw [Nat.mod_eq_sub_mod (by omega : m2 ≤ s + k.1), Nat.mod_eq_of_lt hlt]
      rw [hsub]
      have : s + k.1 - m2 + m2 - s = k.1 := by omega
      rw [this, Nat.mod_eq_of_lt hklt]
      exact k.2

private lemma biregEdge_col_card (m1 m2 d12 d21 : ℕ) (hm2 : 0 < m2) (hd : d12 ≤ m2)
    (hbal : m1 * d12 = m2 * d21) (j : Fin m2) :
    (Finset.univ.filter fun i : Fin m1 => biregEdge m1 m2 d12 i j = true).card = d21 := by
  by_cases hd0 : d12 = 0
  · subst hd0
    have hd21 : d21 = 0 := by nlinarith
    subst hd21
    simp [biregEdge]
  · have hdpos : 0 < d12 := Nat.pos_of_ne_zero hd0
    let S := Finset.univ.filter fun p : Fin m1 × Fin d12 => (p.1.1 * d12 + p.2.1) % m2 = j.1
    have hcard1 : (Finset.univ.filter fun i : Fin m1 => biregEdge m1 m2 d12 i j = true).card =
        S.card := by
      symm
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [biregEdge_iff_exists m1 m2 d12 hm2 hd]
        exact ⟨p.2, hp⟩
      · intro p1 hp1 p2 hp2 hfst
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        apply Prod.ext hfst
        apply Fin.ext
        have h1 : (p1.1.1 * d12 + p1.2.1) % m2 = (p1.1.1 * d12 + p2.2.1) % m2 := by
          rw [hp1, ← hp2, hfst]
        have hk1 : p1.2.1 < m2 := lt_of_lt_of_le p1.2.2 hd
        have hk2 : p2.2.1 < m2 := lt_of_lt_of_le p2.2.2 hd
        have hmod : (p1.1.1 * d12 % m2 + p1.2.1) % m2 = (p1.1.1 * d12 % m2 + p2.2.1) % m2 := by
          simpa [Nat.add_mod] using h1
        set s := p1.1.1 * d12 % m2
        have hs : s < m2 := Nat.mod_lt _ hm2
        by_cases c1 : s + p1.2.1 < m2 <;> by_cases c2 : s + p2.2.1 < m2
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
        · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
              Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt c2] at hmod; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [biregEdge_iff_exists m1 m2 d12 hm2 hd] at hi
        rcases hi with ⟨k, hk⟩
        exact ⟨(i, k), by simp [S, hk], rfl⟩
    have hcard2 : S.card = (Finset.univ : Finset (Fin d21)).card := by
      refine Finset.card_bij
        (fun p hp => ⟨(p.1.1 * d12 + p.2.1) / m2, by
          have hlt : p.1.1 * d12 + p.2.1 < m1 * d12 := by
            have h1 := Nat.mul_le_mul_right d12 (Nat.succ_le_of_lt p.1.2)
            have h2 : (p.1.1 + 1) * d12 = p.1.1 * d12 + d12 := by ring
            have h3 : p.2.1 < d12 := p.2.2
            linarith
          rw [hbal] at hlt
          exact Nat.div_lt_of_lt_mul (by linarith)⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 hq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hq' : (p1.1.1 * d12 + p1.2.1) / m2 = (p2.1.1 * d12 + p2.2.1) / m2 :=
          congr_arg Fin.val hq
        have hval : p1.1.1 * d12 + p1.2.1 = p2.1.1 * d12 + p2.2.1 := by
          have e1 := Nat.div_add_mod (p1.1.1 * d12 + p1.2.1) m2
          have e2 := Nat.div_add_mod (p2.1.1 * d12 + p2.2.1) m2
          rw [hq', hp1] at e1
          rw [hp2] at e2
          linarith
        have hfst : p1.1.1 = p2.1.1 := by
          have hdiv := congr_arg (· / d12) hval
          rw [mul_comm p1.1.1 d12, mul_comm p2.1.1 d12,
            Nat.mul_add_div hdpos, Nat.mul_add_div hdpos,
            Nat.div_eq_of_lt p1.2.2, Nat.div_eq_of_lt p2.2.2, add_zero, add_zero] at hdiv
          exact hdiv
        have hsnd : p1.2.1 = p2.2.1 := by
          rw [hfst] at hval
          omega
        exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)
      · intro q _
        let N := q.1 * m2 + j.1
        have hN : N < m1 * d12 := by
          rw [hbal]
          have h1 := Nat.mul_le_mul_left m2 (Nat.succ_le_of_lt q.2)
          have h2 : m2 * (q.1 + 1) = q.1 * m2 + m2 := by ring
          have h3 : j.1 < m2 := j.2
          dsimp only [N]
          linarith
        let i : Fin m1 := ⟨N / d12, Nat.div_lt_of_lt_mul (by linarith)⟩
        let k : Fin d12 := ⟨N % d12, Nat.mod_lt _ hdpos⟩
        refine ⟨(i, k), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hik : i.1 * d12 + k.1 = N := by
            have := Nat.div_add_mod N d12
            dsimp only [i, k]
            linarith
          rw [hik]
          simp [N, Nat.mod_eq_of_lt j.2]
        · apply Fin.ext
          dsimp only
          have hik : i.1 * d12 + k.1 = N := by
            have := Nat.div_add_mod N d12
            dsimp only [i, k]
            linarith
          rw [hik]
          dsimp only [N]
          rw [mul_comm q.1 m2, Nat.mul_add_div hm2, Nat.div_eq_of_lt j.2, add_zero]
    rw [hcard1, hcard2, Finset.card_univ, Fintype.card_fin]

-- Cartesian square of B8Z and cell sizes for Theorem 4.2 (r = 3)

private def B2Z (p q : Fin 8 × Fin 8) : ℤ :=
  (if p.2 = q.2 then B8Z p.1 q.1 else 0) + (if p.1 = q.1 then B8Z p.2 q.2 else 0)

private lemma B2Z_cast (p q : Fin 8 × Fin 8) :
    (B2Z p q : ℝ) = cartSqMat B8 p q := by
  simp only [B2Z, cartSqMat, B8, Int.cast_add]
  congr 1 <;> split_ifs <;> simp

private lemma B2Z_diag (p : Fin 8 × Fin 8) : B2Z p p = 0 := by
  simp [B2Z, B8Z_diag]

private lemma B2Z_skew (p q : Fin 8 × Fin 8) : B2Z q p = -B2Z p q := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp only [B2Z]
  by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2
  · subst h1; subst h2; simp [B8Z_diag]
  · subst h1
    simp only [h2, Ne.symm h2, ↓reduceIte, zero_add]
    exact B8Z_skew p2 q2
  · subst h2
    simp only [h1, Ne.symm h1, ↓reduceIte, add_zero]
    exact B8Z_skew p1 q1
  · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private lemma B2Z_vals (p q : Fin 8 × Fin 8) :
    B2Z p q = 0 ∨ (B2Z p q).natAbs = 1 ∨ (B2Z p q).natAbs = 3 := by
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · simp [B2Z, h1, h2, B8Z_diag]
  · simp only [B2Z, h1, h2, ↓reduceIte, zero_add]
    exact B8Z_vals p.2 q.2
  · simp only [B2Z, h1, h2, ↓reduceIte, add_zero]
    exact B8Z_vals p.1 q.1
  · simp [B2Z, h1, h2]

private def isDiagSix (p : Fin 8 × Fin 8) : Bool :=
  decide (p.1 = p.2 ∧ p.1.1 < 6)

private def cellFactor (p : Fin 8 × Fin 8) : ℕ :=
  if isDiagSix p then 1
  else if p.1.1 < 6 ∧ B8Z p.2 p.1 ≠ 0 then (B8Z p.2 p.1).natAbs
  else if p.2.1 < 6 ∧ B8Z p.1 p.2 ≠ 0 then (B8Z p.1 p.2).natAbs
  else 1

private def cellSize (p : Fin 8 × Fin 8) : ℕ :=
  if isDiagSix p then 1 else 3 * cellFactor p

private lemma cellFactor_vals (p : Fin 8 × Fin 8) :
    cellFactor p = 1 ∨ cellFactor p = 3 := by
  unfold cellFactor
  split_ifs with h1 h2 h3
  · left; rfl
  · rcases B8Z_vals p.2 p.1 with h0 | h | h
    · exact absurd h0 h2.2
    · left; exact h
    · right; exact h
  · rcases B8Z_vals p.1 p.2 with h0 | h | h
    · exact absurd h0 h3.2
    · left; exact h
    · right; exact h
  · left; rfl

private lemma cellSize_pos (p : Fin 8 × Fin 8) : 0 < cellSize p := by
  unfold cellSize
  rcases cellFactor_vals p with h | h <;> split_ifs <;> omega

private lemma cellSize_ge_three_of_not_diag (p : Fin 8 × Fin 8) (hp : isDiagSix p = false) :
    3 ≤ cellSize p := by
  unfold cellSize
  rw [hp]
  rcases cellFactor_vals p with h | h <;> simp [h]

private lemma B2Z_diag_indep (p q : Fin 8 × Fin 8)
    (hp : isDiagSix p = true) (hq : isDiagSix q = true) : B2Z p q = 0 := by
  simp only [isDiagSix, decide_eq_true_eq] at hp hq
  by_cases h : p.1 = q.1
  · have hpq : p = q := Prod.ext h (by rw [← hp.1, ← hq.1, h])
    rw [hpq, B2Z_diag]
  · have h2 : p.2 ≠ q.2 := by rw [← hp.1, ← hq.1]; exact h
    simp [B2Z, h, h2]

private lemma cellSize_div_and_cap (p q : Fin 8 × Fin 8) (hne : B2Z p q ≠ 0) :
    cellSize p ∣ 3 * (B2Z p q).natAbs * cellSize q ∧
    cellSize q ∣ 3 * (B2Z p q).natAbs * cellSize p ∧
    3 * (B2Z p q).natAbs ≤ cellSize p * cellSize q := by
  have hw : (B2Z p q).natAbs = 1 ∨ (B2Z p q).natAbs = 3 := by
    rcases B2Z_vals p q with h0 | h | h
    · exact absurd h0 hne
    · left; exact h
    · right; exact h
  by_cases hp : isDiagSix p = true
  · have hq : isDiagSix q = false := by
      by_contra hqt
      have hqt' : isDiagSix q = true := by revert hqt; cases isDiagSix q <;> simp
      exact hne (B2Z_diag_indep p q hp hqt')
    have hsp : cellSize p = 1 := by simp [cellSize, hp]
    have hcfq : cellFactor q = (B2Z p q).natAbs := by
      simp only [isDiagSix, decide_eq_true_eq] at hp
      have hcf : cellFactor q = (B2Z p q).natAbs := by
        unfold cellFactor
        rw [hq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := by
            intro h2
            have hpq : p = q := Prod.ext h1 h2
            rw [hpq, B2Z_diag] at hne
            exact hne rfl
          have hB : B2Z p q = B8Z p.2 q.2 := by simp [B2Z, h1, h2]
          have hq1 : q.1.1 < 6 := by rw [← h1]; exact hp.2
          have hB' : B8Z q.2 q.1 ≠ 0 := by
            rw [← h1, hp.1, B8Z_skew]; intro hz; apply hne; rw [hB]; omega
          rw [ite_eq_left ⟨hq1, hB'⟩, ← h1, hp.1, B8Z_skew, Int.natAbs_neg, hB]
        · have h2 : p.2 = q.2 := by
            by_contra h2
            exact hne (by simp [B2Z, h1, h2])
          have hB : B2Z p q = B8Z p.1 q.1 := by simp [B2Z, h1, h2]
          have hq2 : q.2.1 < 6 := by rw [← h2, ← hp.1]; exact hp.2
          have hB' : B8Z q.1 q.2 ≠ 0 := by
            rw [← h2, ← hp.1, B8Z_skew]; intro hz; apply hne; rw [hB]; omega
          by_cases hq1 : q.1.1 < 6 ∧ B8Z q.2 q.1 ≠ 0
          · rw [ite_eq_left hq1, ← h2, ← hp.1, hB]
          · rw [ite_eq_right hq1, ite_eq_left ⟨hq2, hB'⟩, ← h2, ← hp.1, B8Z_skew, Int.natAbs_neg, hB]
      exact hcf
    have hsq : cellSize q = 3 * (B2Z p q).natAbs := by simp [cellSize, hq, hcfq]
    rw [hsp, hsq]
    refine ⟨one_dvd _, ⟨1, by ring⟩, ?_⟩
    omega
  · have hpf : isDiagSix p = false := by revert hp; cases isDiagSix p <;> simp
    by_cases hq : isDiagSix q = true
    · have hsq : cellSize q = 1 := by simp [cellSize, hq]
      have hcfp : cellFactor p = (B2Z p q).natAbs := by
        simp only [isDiagSix, decide_eq_true_eq] at hq
        unfold cellFactor
        rw [hpf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := by
            intro h2
            have hpq : p = q := Prod.ext h1 h2
            rw [hpq, B2Z_diag] at hne
            exact hne rfl
          have hB : B2Z p q = B8Z p.2 q.2 := by simp [B2Z, h1, h2]
          have hp1 : p.1.1 < 6 := by rw [h1]; exact hq.2
          have hB' : B8Z p.2 p.1 ≠ 0 := by
            rw [h1, hq.1]; intro hz; exact hne (by rw [hB, hz])
          rw [ite_eq_left ⟨hp1, hB'⟩, h1, hq.1, hB]
        · have h2 : p.2 = q.2 := by
            by_contra h2
            exact hne (by simp [B2Z, h1, h2])
          have hB : B2Z p q = B8Z p.1 q.1 := by simp [B2Z, h1, h2]
          have hp2 : p.2.1 < 6 := by rw [h2, ← hq.1]; exact hq.2
          have hB' : B8Z p.1 p.2 ≠ 0 := by
            rw [h2, ← hq.1]; intro hz; exact hne (by rw [hB, hz])
          by_cases hp1 : p.1.1 < 6 ∧ B8Z p.2 p.1 ≠ 0
          · rw [ite_eq_left hp1, h2, ← hq.1, B8Z_skew, Int.natAbs_neg, hB]
          · rw [ite_eq_right hp1, ite_eq_left ⟨hp2, hB'⟩, h2, ← hq.1, hB]
      have hsp : cellSize p = 3 * (B2Z p q).natAbs := by simp [cellSize, hpf, hcfp]
      rw [hsp, hsq]
      refine ⟨⟨1, by ring⟩, one_dvd _, ?_⟩
      omega
    · have hqf : isDiagSix q = false := by revert hq; cases isDiagSix q <;> simp
      have hsp : cellSize p = 3 * cellFactor p := by simp [cellSize, hpf]
      have hsq : cellSize q = 3 * cellFactor q := by simp [cellSize, hqf]
      rw [hsp, hsq]
      rcases cellFactor_vals p with hpv | hpv <;>
        rcases cellFactor_vals q with hqv | hqv <;>
        rcases hw with hwv | hwv <;>
        rw [hpv, hqv, hwv] <;>
        refine ⟨by decide, by decide, by decide⟩

private def degBlock (p q : Fin 8 × Fin 8) : ℕ :=
  (3 * (B2Z p q).natAbs * cellSize q) / cellSize p

private lemma degBlock_mul (p q : Fin 8 × Fin 8) (hne : B2Z p q ≠ 0) :
    degBlock p q * cellSize p = 3 * (B2Z p q).natAbs * cellSize q := by
  exact Nat.div_mul_cancel (cellSize_div_and_cap p q hne).1

private lemma degBlock_le (p q : Fin 8 × Fin 8) (hne : B2Z p q ≠ 0) :
    degBlock p q ≤ cellSize q ^ 2 := by
  have h1 := degBlock_mul p q hne
  have hcap := (cellSize_div_and_cap p q hne).2.2
  have hpos := cellSize_pos p
  nlinarith

private lemma degBlock_bal (p q : Fin 8 × Fin 8) (hne : B2Z p q ≠ 0) :
    cellSize p ^ 2 * degBlock p q = cellSize q ^ 2 * degBlock q p := by
  have hne' : B2Z q p ≠ 0 := by rw [B2Z_skew]; omega
  have h1 := degBlock_mul p q hne
  have h2 := degBlock_mul q p hne'
  have habs : (B2Z q p).natAbs = (B2Z p q).natAbs := by rw [B2Z_skew, Int.natAbs_neg]
  rw [habs] at h2
  nlinarith

private def vIdx (p : Fin 8 × Fin 8) : ℕ := p.1.1 * 8 + p.2.1

private lemma vIdx_inj {p q : Fin 8 × Fin 8} (h : vIdx p = vIdx q) : p = q := by
  have h1 : p.1.1 = q.1.1 := by
    simp only [vIdx] at h
    have hp := p.2.2
    have hq := q.2.2
    omega
  have h2 : p.2.1 = q.2.1 := by
    simp only [vIdx] at h; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private abbrev BlowupV := Σ p : Fin 8 × Fin 8, Fin (cellSize p ^ 2)

private def AY : Matrix BlowupV BlowupV ℝ :=
  fun x y =>
    if B2Z x.1 y.1 = 0 then 0
    else if vIdx x.1 < vIdx y.1 then
      if biregEdge (cellSize x.1 ^ 2) (cellSize y.1 ^ 2) (degBlock x.1 y.1) x.2 y.2 then
        if 0 < B2Z x.1 y.1 then 1 else -1
      else 0
    else if vIdx y.1 < vIdx x.1 then
      if biregEdge (cellSize y.1 ^ 2) (cellSize x.1 ^ 2) (degBlock y.1 x.1) y.2 x.2 then
        if 0 < B2Z y.1 x.1 then -1 else 1
      else 0
    else 0

private lemma AY_diag (x : BlowupV) : AY x x = 0 := by
  simp [AY, B2Z_diag]

private lemma AY_skew (x y : BlowupV) : AY y x = -AY x y := by
  unfold AY
  by_cases h0 : B2Z x.1 y.1 = 0
  · have h0' : B2Z y.1 x.1 = 0 := by rw [B2Z_skew, h0]; rfl
    simp [h0, h0']
  · have h0' : B2Z y.1 x.1 ≠ 0 := by rw [B2Z_skew]; omega
    simp only [h0, h0', ↓reduceIte]
    by_cases hlt : vIdx x.1 < vIdx y.1
    · have hgt : ¬ vIdx y.1 < vIdx x.1 := by omega
      simp only [hlt, hgt, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases hgt : vIdx y.1 < vIdx x.1
      · simp only [hlt, hgt, ↓reduceIte]
        split_ifs <;> norm_num
      · have heq : x.1 = y.1 := vIdx_inj (by omega)
        rw [heq, B2Z_diag] at h0
        exact absurd rfl h0

private lemma AY_vals (x y : BlowupV) : AY x y = 0 ∨ AY x y = 1 ∨ AY x y = -1 := by
  unfold AY
  split_ifs <;> simp

private noncomputable def Qmat : Matrix BlowupV (Fin 8 × Fin 8) ℝ :=
  fun x q => if x.1 = q then 1 / (cellSize x.1 : ℝ) else 0

private lemma AY_intertwine : AY * Qmat = Qmat * ((3 : ℝ) • cartSqMat B8) := by
  ext x q
  simp only [Matrix.mul_apply, Qmat, Matrix.smul_apply, smul_eq_mul]
  have hR : (∑ r : Fin 8 × Fin 8, (if x.1 = r then 1 / (cellSize x.1 : ℝ) else 0) *
      (3 * cartSqMat B8 r q)) = (3 * (B2Z x.1 q : ℝ)) / (cellSize x.1 : ℝ) := by
    have : ∀ r : Fin 8 × Fin 8,
        (if x.1 = r then 1 / (cellSize x.1 : ℝ) else 0) * (3 * cartSqMat B8 r q) =
        if r = x.1 then (1 / (cellSize x.1 : ℝ)) * (3 * cartSqMat B8 r q) else 0 := by
      intro r
      by_cases h : r = x.1
      · subst h; simp
      · have h' : x.1 ≠ r := Ne.symm h
        simp [h, h']
    simp_rw [this]
    simp [Finset.sum_ite_eq', ← B2Z_cast]
    ring
  rw [hR]
  have hL : (∑ y : BlowupV, AY x y * (if y.1 = q then 1 / (cellSize y.1 : ℝ) else 0)) =
      (∑ j : Fin (cellSize q ^ 2), AY x ⟨q, j⟩) / (cellSize q : ℝ) := by
    rw [Fintype.sum_sigma]
    have : ∀ p : Fin 8 × Fin 8,
        (∑ j : Fin (cellSize p ^ 2), AY x ⟨p, j⟩ *
          (if p = q then 1 / (cellSize p : ℝ) else 0)) =
        if p = q then (∑ j : Fin (cellSize p ^ 2), AY x ⟨p, j⟩) / (cellSize p : ℝ) else 0 := by
      intro p
      by_cases h : p = q
      · subst h
        simp only [↓reduceIte, div_eq_mul_inv, one_mul, Finset.sum_mul]
      · simp [h]
    simp_rw [this]
    simp [Finset.sum_ite_eq']
  rw [hL]
  by_cases h0 : B2Z x.1 q = 0
  · have hzero : ∀ j : Fin (cellSize q ^ 2), AY x ⟨q, j⟩ = 0 := by
      intro j; simp [AY, h0]
    simp [hzero, h0]
  · have hpos_p : (0 : ℝ) < (cellSize x.1 : ℝ) := Nat.cast_pos.mpr (cellSize_pos x.1)
    have hpos_q : (0 : ℝ) < (cellSize q : ℝ) := Nat.cast_pos.mpr (cellSize_pos q)
    have hm1 : 0 < cellSize x.1 ^ 2 := by have := cellSize_pos x.1; positivity
    have hm2 : 0 < cellSize q ^ 2 := by have := cellSize_pos q; positivity
    have hsgn : (B2Z x.1 q : ℝ) =
        (if 0 < B2Z x.1 q then (1 : ℝ) else -1) * ((B2Z x.1 q).natAbs : ℝ) := by
      split_ifs with hgt
      · have hcast : ((B2Z x.1 q).natAbs : ℤ) = B2Z x.1 q := Int.natAbs_of_nonneg (by omega)
        have hR : ((B2Z x.1 q).natAbs : ℝ) = (B2Z x.1 q : ℝ) := by
          rw [← Int.cast_natCast, hcast]
        linarith
      · have hcast : ((B2Z x.1 q).natAbs : ℤ) = -B2Z x.1 q := by
          have h1 := Int.natAbs_of_nonneg (by omega : 0 ≤ -B2Z x.1 q)
          rwa [Int.natAbs_neg] at h1
        have hR : ((B2Z x.1 q).natAbs : ℝ) = -(B2Z x.1 q : ℝ) := by
          rw [← Int.cast_natCast, hcast, Int.cast_neg]
        linarith
    have hdmul : (degBlock x.1 q : ℝ) * (cellSize x.1 : ℝ) =
        3 * ((B2Z x.1 q).natAbs : ℝ) * (cellSize q : ℝ) := by
      exact_mod_cast degBlock_mul x.1 q h0
    have hsum_eq : (∑ j : Fin (cellSize q ^ 2), AY x ⟨q, j⟩) =
        (if 0 < B2Z x.1 q then (1 : ℝ) else -1) * (degBlock x.1 q : ℝ) := by
      by_cases hlt : vIdx x.1 < vIdx q
      · have hcard := biregEdge_row_card (cellSize x.1 ^ 2) (cellSize q ^ 2)
          (degBlock x.1 q) hm2 (degBlock_le x.1 q h0) x.2
        have hterm : ∀ j : Fin (cellSize q ^ 2), AY x ⟨q, j⟩ =
            if biregEdge (cellSize x.1 ^ 2) (cellSize q ^ 2) (degBlock x.1 q) x.2 j = true then
              (if 0 < B2Z x.1 q then (1 : ℝ) else -1)
            else 0 := by
          intro j; simp [AY, h0, hlt]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          hcard, mul_comm]
      · have hgt : vIdx q < vIdx x.1 := by
          by_contra hng
          have heq : x.1 = q := vIdx_inj (by omega)
          rw [heq, B2Z_diag] at h0
          exact h0 rfl
        have h0' : B2Z q x.1 ≠ 0 := by rw [B2Z_skew]; omega
        have hcard := biregEdge_col_card (cellSize q ^ 2) (cellSize x.1 ^ 2)
          (degBlock q x.1) (degBlock x.1 q) hm1 (degBlock_le q x.1 h0')
          (degBlock_bal q x.1 h0') x.2
        have hsgn_flip : (if 0 < B2Z q x.1 then (-1 : ℝ) else 1) =
            (if 0 < B2Z x.1 q then (1 : ℝ) else -1) := by
          rw [B2Z_skew]
          split_ifs <;> first | rfl | omega
        have hterm : ∀ j : Fin (cellSize q ^ 2), AY x ⟨q, j⟩ =
            if biregEdge (cellSize q ^ 2) (cellSize x.1 ^ 2) (degBlock q x.1) j x.2 = true then
              (if 0 < B2Z x.1 q then (1 : ℝ) else -1)
            else 0 := by
          intro j; simp [AY, h0, hlt, hgt, hsgn_flip]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          hcard, mul_comm]
    rw [hsum_eq, hsgn]
    field_simp [ne_of_gt hpos_p, ne_of_gt hpos_q]
    nlinarith

-- Part 4: Main theorem

theorem wishpool_solution : wishpool_target_prop := by
  let e : BlowupV ≃ Fin (Fintype.card BlowupV) := Fintype.equivFin BlowupV
  let A : Matrix (Fin (Fintype.card BlowupV)) (Fin (Fintype.card BlowupV)) ℝ :=
    Matrix.reindex e e AY
  let a0 : BlowupV := ⟨(0, 0), ⟨0, by decide⟩⟩
  refine ⟨Fintype.card BlowupV, A, e a0, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x
      simpa [A] using AY_diag (e.symm x)
    · intro x y
      simpa [A] using AY_skew (e.symm x) (e.symm y)
    · intro x y
      simpa [A] using AY_vals (e.symm x) (e.symm y)
  · have hentry : ∀ (t : ℝ) (x : BlowupV),
        NormedSpace.exp (t • A) (e x) (e a0) =
          (NormedSpace.exp ((3 * t) • B8) x.1.1 0 * NormedSpace.exp ((3 * t) • B8) x.1.2 0) /
            (cellSize x.1 : ℝ) := by
      intro t x
      rw [mat_exp_reindex e AY t x a0]
      have hinter := mat_exp_intertwine AY ((3 : ℝ) • cartSqMat B8) Qmat AY_intertwine t
      have h := congr_fun (congr_fun hinter x) (0, 0)
      have hL : (NormedSpace.exp (t • AY) * Qmat) x (0, 0) = NormedSpace.exp (t • AY) x a0 := by
        simp only [Matrix.mul_apply, Qmat]
        have hcs0 : cellSize (0, 0) = 1 := by decide
        have hsum : ∀ y : BlowupV,
            NormedSpace.exp (t • AY) x y * (if y.1 = (0, 0) then 1 / (cellSize y.1 : ℝ) else 0) =
            if y = a0 then NormedSpace.exp (t • AY) x y else 0 := by
          intro y
          by_cases hy : y = a0
          · subst hy; simp [a0, hcs0]
          · by_cases hy1 : y.1 = (0, 0)
            · exfalso
              apply hy
              rcases y with ⟨p, k⟩
              dsimp only at hy1
              subst hy1
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have hk : k.1 < 1 := by simpa [hcs0] using k.2
              change k.1 = 0
              omega
            · simp [hy, hy1]
        simp_rw [hsum]
        simp [Finset.sum_ite_eq']
      have hR : (Qmat * NormedSpace.exp (t • ((3 : ℝ) • cartSqMat B8))) x (0, 0) =
          (NormedSpace.exp ((3 * t) • B8) x.1.1 0 * NormedSpace.exp ((3 * t) • B8) x.1.2 0) /
            (cellSize x.1 : ℝ) := by
        simp only [Matrix.mul_apply, Qmat]
        have hterm : ∀ r : Fin 8 × Fin 8,
            (if x.1 = r then 1 / (cellSize x.1 : ℝ) else 0) *
              NormedSpace.exp (t • ((3 : ℝ) • cartSqMat B8)) r (0, 0) =
            if r = x.1 then
              (1 / (cellSize x.1 : ℝ)) * NormedSpace.exp (t • ((3 : ℝ) • cartSqMat B8)) r (0, 0)
            else 0 := by
          intro r
          by_cases hr : r = x.1
          · subst hr; simp
          · simp [hr, Ne.symm hr]
        simp_rw [hterm]
        simp [Finset.sum_ite_eq', smul_smul]
        have h3t : t * 3 = 3 * t := mul_comm t 3
        rw [h3t, mat_exp_cartesian_square B8 (3 * t) x.1.1 x.1.2 0 0]
        ring
      rw [hL, hR] at h
      exact h
    let targetFin : Fin 6 → Fin (Fintype.card BlowupV) := fun j =>
      e ⟨(⟨j.1, by omega⟩, ⟨j.1, by omega⟩),
        ⟨0, by
          have : cellSize (⟨j.1, by omega⟩, ⟨j.1, by omega⟩) = 1 := by
            simp [cellSize, isDiagSix, j.2]
          rw [this]; norm_num⟩⟩
    have htarget_inj : Function.Injective targetFin := by
      intro j1 j2 h
      have h1 := e.injective h
      have h2 := congr_arg Sigma.fst h1
      have h3 := congr_arg Prod.fst h2
      exact Fin.ext (by simpa using congr_arg Fin.val h3)
    have hclass : SixVertexPST.completeClass A (e a0) = Finset.univ.image targetFin := by
      ext b
      simp only [SixVertexPST.completeClass, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨t, _, ht⟩
        have hb : b = e (e.symm b) := (e.apply_symm_apply b).symm
        rw [hb, hentry t (e.symm b)] at ht
        by_cases hd : isDiagSix (e.symm b).1 = true
        · simp only [isDiagSix, decide_eq_true_eq] at hd
          let j : Fin 6 := ⟨(e.symm b).1.1.1, hd.2⟩
          refine ⟨j, ?_⟩
          rw [hb]
          dsimp only [targetFin]
          congr 1
          rcases hsb : e.symm b with ⟨⟨p1, p2⟩, k⟩
          have hp12 : p1 = p2 := by simpa [hsb] using hd.1
          have hp16 : p1.1 < 6 := by simpa [hsb] using hd.2
          have hcs1 : cellSize (p1, p2) = 1 := by
            rw [← hp12]
            simp [cellSize, isDiagSix, hp16]
          have hfst : ((⟨j.1, by omega⟩ : Fin 8), (⟨j.1, by omega⟩ : Fin 8)) = (p1, p2) := by
            apply Prod.ext
            · apply Fin.ext; simp [j, hsb]
            · apply Fin.ext; simp [j, hsb, hp12]
          refine Sigma.ext hfst ?_
          have hk : k.1 = 0 := Nat.lt_one_iff.mp (by simpa [hcs1] using k.2)
          have hfin : ∀ {n m : ℕ} (hnm : n = m) (x : Fin n) (y : Fin m), x.1 = y.1 → HEq x y := by
            intro n m hnm x y hxy
            subst hnm
            exact heq_of_eq (Fin.ext hxy)
          exact hfin (congrArg (fun p => cellSize p ^ 2) hfst) _ k hk.symm
        · have hdf : isDiagSix (e.symm b).1 = false := by
            revert hd; cases isDiagSix (e.symm b).1 <;> simp
          have hcs3 : (3 : ℝ) ≤ (cellSize (e.symm b).1 : ℝ) := by
            exact_mod_cast cellSize_ge_three_of_not_diag _ hdf
          have hle1 := mat_exp_skew_entry_abs_le_one B8 B8_skew (3 * t) (e.symm b).1.1 0
          have hle2 := mat_exp_skew_entry_abs_le_one B8 B8_skew (3 * t) (e.symm b).1.2 0
          have habs : |(NormedSpace.exp ((3 * t) • B8) (e.symm b).1.1 0 *
              NormedSpace.exp ((3 * t) • B8) (e.symm b).1.2 0) /
              (cellSize (e.symm b).1 : ℝ)| ≤ 1 / 3 := by
            rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (cellSize (e.symm b).1 : ℝ))]
            have hprod : |NormedSpace.exp ((3 * t) • B8) (e.symm b).1.1 0| *
                |NormedSpace.exp ((3 * t) • B8) (e.symm b).1.2 0| ≤ 1 := by
              nlinarith [abs_nonneg (NormedSpace.exp ((3 * t) • B8) (e.symm b).1.1 0),
                abs_nonneg (NormedSpace.exp ((3 * t) • B8) (e.symm b).1.2 0)]
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          linarith
      · rintro ⟨j, rfl⟩
        rcases B8_pst_six j with ⟨s, hspos, hs1⟩
        refine ⟨s / 3, by positivity, ?_⟩
        rw [hentry (s / 3)]
        have h3s : 3 * (s / 3) = s := by ring
        have hcs1 : cellSize (⟨j.1, by omega⟩, ⟨j.1, by omega⟩) = 1 := by
          simp [cellSize, isDiagSix, j.2]
        rw [h3s, hs1, hcs1]
        norm_num
    rw [hclass, Finset.card_image_of_injective _ htarget_inj, Finset.card_univ, Fintype.card_fin]
