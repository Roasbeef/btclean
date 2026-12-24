import BtcLean.Impl.ISA.RV64.SegwitCalls
import BtcLean.Impl.ISA.RV64.SegwitPrologue

/-!
  # The branches of the btcd BIP143 serializer on RV64

  The hash type decides which cached hashes the serializer writes. The shape
  of the script code decides between the raw script and the expanded P2WPKH
  form.

  Checked claims:
  * Each branch goes to the block for its case, and memory stays the same.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {r : Nat → Word}
  {o tx row x script size f : Word}

/-- Skip the other case. -/
theorem joinPrevouts (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 208, r, m⟩ (fun u =>
      u.pc = here + 232 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl⟩

/-- Skip the other case. -/
theorem joinSequences (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 292, r, m⟩ (fun u =>
      u.pc = here + 316 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl⟩

/-- Skip the other case. -/
theorem joinOutputs (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 1102, r, m⟩ (fun u =>
      u.pc = here + 1158 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl⟩

/-- Skip the other case. -/
theorem joinNoOutputs (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 1126, r, m⟩ (fun u =>
      u.pc = here + 1158 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl⟩

/-- Skip the other case. -/
theorem joinScript (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 766, r, m⟩ (fun u =>
      u.pc = here + 782 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl⟩

/-- The bit for ANYONECANPAY selects the zero hash. -/
theorem routePrevouts (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 180, r, m⟩ (fun u =>
      u.pc = (if r 6 = 0 then here + 184 else here + 212) ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧
        u.regs 10 = r 10 ∧ u.mem = m) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  refine ⟨_, .refl, ?_, stack, thread, rfl, rfl⟩
  by_cases none : r 6 = 0
  · rw [ite_eq_left none]
    exact (ite_eq_right (by simp [none])).trans (by decide)
  rw [ite_eq_right none]
  exact (ite_eq_left (bne_iff_ne.mpr none)).trans (by decide)

/-- The sequences are hashed only for the hash type ALL without ANYONECANPAY. -/
theorem routeSequences (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (flagAt : readLE m (sp + 76) 4 = f)
    (typeAt : readLE m (sp + 56) 4 = x) :
    CheckedArrives p ⟨here + 232, r, m⟩ (fun u =>
      u.pc = (if f = 0 ∧ x &&& 31 ||| 1 ≠ 3 then here + 264 else here + 296) ∧
        u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, flagAt]
  refine ⟨h.get (by decide), ?_⟩
  by_cases none : f = 0
  · have next : (if (f != 0) = true then here + 296#64 else here + 240#64) = here + 240#64 :=
      ite_eq_right (by simp [none])
    rw [next]
    rv_window text ex
    simp only [stack, typeAt]
    refine ⟨h.get (by decide), _, .refl, ?_, stack, thread, rfl⟩
    have same : (x &&& 31 ||| 1) <<< 32 >>> 32 = x &&& 31 ||| 1 := by bv_decide
    dsimp only
    rw [same]
    by_cases three : x &&& 31 ||| 1 = 3
    · refine ((ite_eq_left (beq_iff_eq.mpr three)).trans ?_).trans
        (ite_eq_right fun both => both.2 three).symm
      decide
    refine ((ite_eq_right fun eq => three (beq_iff_eq.mp eq)).trans ?_).trans
      (ite_eq_left ⟨none, three⟩).symm
    decide
  have next : (if (f != 0) = true then here + 296#64 else here + 240#64) = here + 296#64 :=
    ite_eq_left (bne_iff_ne.mpr none)
  rw [next]
  exact ⟨_, .refl, (ite_eq_right fun both => none both.1).symm, stack, thread, rfl⟩

/-- Find the record of the signed input and save its address. -/
theorem loadRow (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (txAt : readLE m (sp + 128) 8 = tx)
    (indexAt : readLE m (sp + 96) 8 = x) (read : DataAccess p.readable (tx + 8) 8)
    (count : DataAccess p.readable (tx + 16) 8)
    (entry : DataAccess p.readable (readLE m (tx + 8) 8 + x <<< 3) 8)
    (inside : x.toNat < (readLE m (tx + 16) 8).toNat)
    (rowAt : readLE m (readLE m (tx + 8) 8 + x <<< 3) 8 = row) :
    CheckedArrives p ⟨here + 316, r, m⟩ (fun u =>
      u.pc = here + 344 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 11 = row ∧
        u.mem = storeLE 8 m (sp + 120) row) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, txAt, indexAt]
  refine ⟨h.get (by decide), count, h.get (by decide), ?_⟩
  have next : (if decide ((readLE m (tx + 16) 8).toNat ≤ x.toNat) = true then here + 1298#64
      else here + 328#64) = here + 328#64 := ite_eq_right (by simpa using inside)
  rw [next]
  rv_window text ex
  simp only [stack, rowAt]
  exact ⟨read, entry, h.grant (by decide), _, .refl, by dsimp only; decide, stack, thread, rfl, rfl⟩

/-- The script code has the P2WPKH form: OP_0 and a push of 20 bytes. -/
def KeyHash (m : Memory) (script size : Word) : Prop :=
  size = 22 ∧ readLE m script 1 = 0 ∧ readLE m (script + 1) 1 = 20

private theorem away (ne : size ≠ 22) : size + -22 ≠ 0 := by bv_decide

/-- The script code goes to WriteVarBytes unless it has the P2WPKH form. -/
theorem routeScript (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (sizeAt : readLE m (sp + 80) 8 = size)
    (scriptAt : readLE m (sp + 136) 8 = script)
    (first : size = 22 → DataAccess p.readable script 1)
    (second : size = 22 → DataAccess p.readable (script + 1) 1) (wrap : size = 22 → script + 2 ≠ 0)
    [Decidable (KeyHash m script size)] :
    CheckedArrives p ⟨here + 432, r, m⟩ (fun u =>
      u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m ∧
        if KeyHash m script size then u.pc = here + 478 ∧ u.regs 5 = 0
        else u.pc = here + 770 ∧ u.regs 13 = script ∧ u.regs 14 = size) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, sizeAt]
  refine ⟨h.get (by decide), ?_⟩
  have plain {q : Nat → Word} (sp' : q 2 = sp) (g' : q 27 = g) (a4 : q 14 = size)
      (a3 : q 13 = script) (other : ¬KeyHash m script size) :
      CheckedArrives p ⟨here + 472#64, q, m⟩ (fun u => u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m ∧
        if KeyHash m script size then u.pc = here + 478 ∧ u.regs 5 = 0
        else u.pc = here + 770 ∧ u.regs 13 = script ∧ u.regs 14 = size) := by
    rv_window text ex
    refine ⟨_, .refl, sp', g', rfl, ?_⟩
    rw [ite_eq_right other]
    exact ⟨by dsimp only; decide, a3, a4⟩
  by_cases len : size = 22
  swap
  · have next : (if (size + -22 != 0) = true then here + 470#64 else here + 442#64) =
        here + 470#64 := ite_eq_left (bne_iff_ne.mpr (away len))
    rw [next]
    rv_window text ex
    simp only [stack, scriptAt]
    refine ⟨h.get (by decide), _, .refl, stack, thread, rfl, ?_⟩
    rw [ite_eq_right fun form => len form.1]
    exact ⟨by dsimp only; decide, rfl, rfl⟩
  have next : (if (size + -22 != 0) = true then here + 470#64 else here + 442#64) =
      here + 442#64 := by rw [len]; rfl
  rw [next]
  rv_window text ex
  simp only [stack, scriptAt]
  refine ⟨h.get (by decide), first len, ?_⟩
  by_cases zero : readLE m script 1 = 0
  swap
  · rw [ite_eq_left (bne_iff_ne.mpr zero)]
    exact plain stack thread rfl rfl fun form => zero form.2.1
  rw [ite_eq_right (by simp [zero])]
  rv_window text ex
  refine ⟨second len, ?_⟩
  by_cases push : readLE m (script + 1) 1 = 20
  swap
  · rw [ite_eq_left (bne_iff_ne.mpr fun eq => push eq.symm)]
    exact plain stack thread rfl rfl fun form => push form.2.2
  rw [ite_eq_right (by rw [push]; decide)]
  rv_window text ex
  rv_window text ex
  refine ⟨_, .refl, stack, thread, rfl, ?_⟩
  rw [ite_eq_left ⟨len, zero, push⟩]
  refine ⟨(ite_eq_right ?_).trans (by decide), by dsimp only [put]; rw [len]; rfl⟩
  exact fun eq => wrap len (beq_iff_eq.mp eq)

/-- The output mode decides between the cached hash, the hash of one output and
the zero hash. -/
theorem routeOutputs (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (modeAt : readLE m (sp + 72) 4 = x)
    (flagAt : readLE m (sp + 76) 4 = f) (txAt : readLE m (sp + 128) 8 = tx)
    (indexAt : readLE m (sp + 96) 8 = o) (count : DataAccess p.readable (tx + 40) 8) :
    CheckedArrives p ⟨here + 932, r, m⟩ (fun u =>
      u.regs 2 = sp ∧ u.regs 27 = g ∧ u.mem = m ∧ u.pc =
        if x ≠ 3 then here + 1130
        else if f = 3 ∧
        o.toInt < (readLE m (tx + 40) 8).toInt then here + 962 else here + 1106) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, modeAt]
  refine ⟨h.get (by decide), ?_⟩
  by_cases three : x = 3
  swap
  · rw [ite_eq_left (bne_iff_ne.mpr three)]
    exact ⟨_, .refl, stack, thread, rfl, (ite_eq_left three).symm⟩
  rw [ite_eq_right (by simp [three])]
  rv_window text ex
  simp only [stack, flagAt]
  refine ⟨h.get (by decide), ?_⟩
  by_cases single : f = 3
  swap
  · rw [ite_eq_left (bne_iff_ne.mpr fun eq => single eq.symm)]
    exact ⟨_, .refl, stack, thread, rfl, ((ite_eq_right fun ne => ne three).trans
      (ite_eq_right fun both => single both.1)).symm⟩
  rw [ite_eq_right (by simp [single])]
  rv_window text ex
  simp only [stack, txAt, indexAt]
  refine ⟨h.get (by decide), count, h.get (by decide), _, .refl, stack, thread, rfl, ?_⟩
  by_cases inside : o.toInt < (readLE m (tx + 40) 8).toInt
  · refine (ite_eq_right ?_).trans ((ite_eq_right fun ne => ne three).trans
      (ite_eq_left ⟨single, inside⟩)).symm
    simpa using inside
  refine (ite_eq_left ?_).trans ((ite_eq_right fun ne => ne three).trans
    (ite_eq_right fun both => inside both.2)).symm
  simpa using inside

end BtcLean.Impl.ISA.RV64.Segwit
