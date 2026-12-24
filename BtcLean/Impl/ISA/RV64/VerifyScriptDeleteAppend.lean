import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteShift
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteTransfer

/-!
  # Copying the pending bytes into the result

  With room in place the scan stores the new tagged size and copies the
  pending bytes one at a time. An empty pending range skips the loop.

  Checked claims:
  * The library moves zero bytes and returns to the linked address.
  * The result finally holds the kept bytes followed by the pending bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable readable writable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame DeleteLive DeleteSaved codeCount read_storeWord zeroMove writableAt
  codeData)
open scoped KeyHash ForwardCopy

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {idx n len size removed : Nat} {dst : Word}
  {script code pattern kept : List UInt8} {data : Word} {s t u : State}

/-- The registers after the zero-length move has returned. -/
def Moved (r q : Nat → Word) (dst : Word) (size idx n removed : Nat) : Prop :=
  Pending r q size idx n removed ∧ q 9 = dst

/-- The scan passes an empty suffix to the linked library move. -/
theorem askShift
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Moved r q dst size idx n removed) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 154, q, m⟩ (fun t =>
      t.pc = coreRV64MemmovePLTBase ∧ t.regs 1 = coreRV64FindAndDeleteBase + 164 ∧
      Moved r t.regs dst size idx n removed ∧ t.regs 11 = dst ∧ t.regs 10 = q 10 ∧
      t.regs 12 = q 12 ∧ t.mem = m) := by
  obtain ⟨⟨cursors, wide, low, next⟩, at'⟩ := regs
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, ⟨⟨?_, wide, low, next⟩, at'⟩, at', rfl, rfl, rfl⟩
  simpa (config := { decide := true }) only [Cursors, DeleteLive, put_apply, ↓reduceIte]
    using cursors

/-- The new tagged size is stored before the first byte is copied. -/
theorem storeCount
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Moved r q dst size idx n removed)
    (count : readLE m (deleteFrame + 100) 4 = word (codeCount len - n))
    (fit : n ≤ len) (bound : len ≤ 10000) (src : idx + n ≤ size) (limit : size ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 164, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + (if n = 0 then 198 else 176) ∧
      Moved r t.regs dst size idx n removed ∧ t.regs 22 = word (codeCount len) ∧
      t.mem = storeLE 4 m (deleteFrame + 100) (word (codeCount len))) := by
  obtain ⟨⟨cursors, wide, low, next⟩, at'⟩ := regs
  have held := cursors
  obtain ⟨⟨top, _⟩, cur, _⟩ := held
  have total : len ≤ codeCount len ∧ codeCount len ≤ len + 29 := by
    unfold codeCount
    split <;> omega
  have same : (codeAt size (idx + n) == codeAt size idx) = decide (n = 0) := by
    have one := codeAt_toNat limit src
    have two := codeAt_toNat limit (by omega : idx ≤ size)
    by_cases zero : n = 0
    · subst zero
      simp
    simp only [zero, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro eq
    rw [eq] at one
    omega
  rv_window mapped ex
  rw [top, count, Tokenizer.extend_small (by omega : codeCount len - n < 2 ^ 31), low, word_add,
    show codeCount len - n + n = codeCount len by omega,
    Tokenizer.extend_small (by omega : codeCount len < 2 ^ 31)]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as saved with [top]
  rw [next, cur, same]
  refine ⟨_, .refl, ?_, ⟨⟨?_, wide, low, next⟩, at'⟩, rfl, rfl⟩
  · by_cases zero : n = 0 <;> simp [zero]
  simpa (config := { decide := true }) only [Cursors, DeleteLive, put_apply, ↓reduceIte]
    using cursors

/-- The addresses used by the byte loop. -/
theorem copyBounds (src : idx + n ≤ size) (limit : size ≤ 10000) (fit : len + n ≤ 10000) :
    Span permissions.readable (codeAt size idx) n ∧
    Span permissions.writable (resultData (len + n) + word len) n ∧
    DisjointRead (resultData (len + n) + word len) n (codeAt size idx) n ∧
    (resultData (len + n) + word len).toNat = (resultData (len + n)).toNat + len := by
  have one := codeAt_toNat limit (by omega : idx ≤ size)
  have two := codeData_toNat size
  have three := resultData_toNat (len + n)
  have four : (resultData (len + n) + word len).toNat = (resultData (len + n)).toNat + len := by
    rw [BitVec.toNat_add, word_toNat (by omega), Nat.mod_eq_of_lt]
    split at three <;> omega
  refine ⟨?_, ?_, away ?_, four⟩
  · by_cases small : size ≤ 28
    · rw [ite_eq_left small] at two
      exact readable (by omega)
    rw [ite_eq_right small] at two
    exact (KeyHash.poolSpan (by omega)).mono fun _ h => h.1
  · by_cases small : len + n ≤ 28
    · rw [ite_eq_left small] at three
      exact writable (by omega) (by omega)
    rw [ite_eq_right small] at three
    exact (KeyHash.poolSpan (by omega)).mono fun _ h => h.2
  split at two <;> split at three <;> omega

/-- The byte loop copies the pending bytes and reloads the stored size. -/
theorem copyPending
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Moved r q (resultData (len + n) + word len) size idx n removed) (pos : 0 < n)
    (count : readLE m (deleteFrame + 100) 4 = word (codeCount (len + n)))
    (src : idx + n ≤ size) (limit : size ≤ 10000) (fit : len + n ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 176, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 198 ∧ Regs r t.regs size (idx + n) (len + n) removed ∧
      Core.Copy.Prefix m t.mem (codeAt size idx) (resultData (len + n) + word len) n n) := by
  obtain ⟨⟨cursors, wide, low, next⟩, at'⟩ := regs
  obtain ⟨read, write, gap, place⟩ := copyBounds src limit fit
  have data := resultData_toNat (len + n)
  have ready : CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 176, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 180 ∧ Cursors r t.regs size idx removed ∧
      t.regs 9 = resultData (len + n) + word len ∧
      t.regs 14 = resultData (len + n) + word len + word n ∧ t.mem = m) := by
    rv_block mapped 180
    rw [at', wide]
    refine ⟨_, .refl, rfl, ?_, at', (BitVec.add_assoc _ _ _).symm ▸ rfl, rfl⟩
    simpa (config := { decide := true }) only [Cursors, DeleteLive, put_apply, ↓reduceIte]
      using cursors
  obtain ⟨v, first, site, held, cur, stop, mem⟩ := ready
  obtain ⟨w, run, pc, copied, reached, _, keep⟩ := ForwardCopy.run
    (fromReg := 8) (toReg := 9) (tmp := 15) (limit := 14)
    (pc := coreRV64FindAndDeleteBase + 180) (done := coreRV64FindAndDeleteBase + 196)
    (r := v.regs) mapped ex read write gap pos (by omega) held.2.1 cur stop (by decide)
    (by rv_copy_step ex)
  rw [← site, ← mem] at run
  obtain ⟨live, _, found, cap, last, op⟩ := held
  rw [← codeAt_add] at reached
  have after : Cursors r w.regs size (idx + n) removed := by
    refine ⟨live.keep fun j hj => ?_, reached, (keep 19 (by decide)).trans found,
      (keep 20 (by decide)).trans cap, (keep 23 (by decide)).trans last,
      (keep 26 (by decide)).trans op⟩
    apply keep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega
  have total : codeCount (len + n) < 2 ^ 31 := by
    unfold codeCount
    split <;> omega
  have field : (deleteFrame + 100).toNat = 29940 := rfl
  have stored : readLE w.mem (deleteFrame + 100) 4 = word (codeCount (len + n)) := by
    refine (copied.1 _ _ (away ?_)).trans count
    split at data <;> omega
  have mapped₁ := run.mapped (first.mapped mapped ex.2) ex.2
  have finish : CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 196, w.regs, w.mem⟩
      (fun t => t.pc = coreRV64FindAndDeleteBase + 198 ∧
        Regs r t.regs size (idx + n) (len + n) removed ∧ t.mem = w.mem) := by
    rv_block mapped₁ 198
    rw [after.1.1, stored, Tokenizer.extend_small total]
    refine ⟨access (by decide), _, .refl, rfl, ⟨?_, rfl⟩, rfl⟩
    simpa (config := { decide := true }) only [Cursors, DeleteLive, put_apply, ↓reduceIte]
      using after
  obtain ⟨t, tail, done, regs, heap⟩ := finish
  rw [← pc] at tail
  exact ⟨t, first.trans (run.trans tail), done, regs, heap ▸ copied⟩

/-- The bytes at position idx of the script code. -/
def codeSlice (code : List UInt8) (idx n : Nat) : List UInt8 := (code.drop idx).take n

theorem codeSlice_length (fit : idx + n ≤ code.length) : (codeSlice code idx n).length = n := by
  rw [codeSlice, List.length_take, List.length_drop]
  omega

/-- Appending a copied range gives the concatenated bytes. -/
theorem rangeAppend {base : Word} {tail : List UInt8}
    (range : Core.ScriptRange m base (base + word kept.length) kept)
    (fits : base.toNat + (kept.length + tail.length) < 2 ^ 64)
    (small : kept.length + tail.length < 2 ^ 31)
    (keep : ∀ i, i < kept.length → heap (base + word i) = m (base + word i))
    (copy : ∀ i, ∀ hi : i < tail.length,
      heap (base + word kept.length + word i) = tail[i].toBitVec) :
    Core.ScriptRange heap base (base + word (kept ++ tail).length) (kept ++ tail) := by
  rw [List.length_append]
  refine ⟨?_, by rwa [List.length_append], fun i hi => ?_⟩
  · rw [BitVec.toNat_add, word_toNat (by omega), Nat.mod_eq_of_lt fits, List.length_append]
  rw [List.length_append] at hi
  by_cases low : i < kept.length
  · rw [List.getElem_append_left low, keep i low]
    exact range.contents i low
  rw [List.getElem_append_right (by omega), ← copy (i - kept.length) (by omega), BitVec.add_assoc,
    word_add]
  congr 3
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After an append the scan is ready to compare at the cursor. -/
structure View (script code pattern kept : List UInt8) (data : Word) (r : Nat → Word)
    (cursor removed : Nat) (s : State) : Prop where
  /-- Control is at the comparison of the remaining length. -/
  pc : s.pc = coreRV64FindAndDeleteBase + 198
  /-- Both arguments and the linked image are intact. -/
  inputs : Inputs script code pattern data s.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r s.mem
  /-- No byte before the cursor is pending. -/
  regs : Regs r s.regs code.length cursor kept.length removed
  /-- The cursor is in memory. -/
  locals : Locals s.mem code.length cursor
  /-- The result object holds the bytes kept so far. -/
  result : Kept kept s.mem

/-- Every loop head reaches the comparison with its pending bytes appended. -/
theorem Loop.append
    (h : Loop script code pattern kept data r idx (idx + n) removed s)
    (src : idx + n ≤ code.length) (bound : kept.length + n ≤ 10000) :
    ∃ t, Steps s t ∧ View script code pattern (kept ++ codeSlice code idx n) data r
      (idx + n) removed t ∧ Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  have limit := h.inputs.code.bound
  obtain ⟨u, start, ⟨⟨site, cursors, nine, ten, twelve, wide, low, next⟩, inputs, saved, locals,
    count, external, bytes⟩, same⟩ := h.shift bound
  have width := codeSlice_length src
  have two := copyBounds src limit bound
  have base := resultData_toNat (kept.length + n)
  have total : kept.length + n ≤ codeCount (kept.length + n) ∧
      codeCount (kept.length + n) < 2 ^ 31 := by
    unfold codeCount
    split <;> omega
  obtain ⟨a, path, pc, link, regs, src₁, dst₁, zero₁, mem⟩ :=
    askShift inputs.mapped ex ⟨⟨cursors, wide, low, next⟩, nine⟩
  rw [← site] at path
  have dst₂ : (resultData (kept.length + n) + word kept.length + word n).toNat =
      (resultData (kept.length + n)).toNat + (kept.length + n) := by
    rw [BitVec.toNat_add, two.2.2.2, word_toNat (by omega), Nat.mod_eq_of_lt]
    · omega
    split at base <;> omega
  have legible : DataAccess permissions.readable
      (resultData (kept.length + n) + word kept.length) 1 := by
    refine ⟨Nat.mod_one _, ?_⟩
    by_cases small : kept.length + n ≤ 28
    · rw [ite_eq_left small] at base
      exact readable (by omega)
    rw [ite_eq_right small] at base
    exact (KeyHash.poolSpan (by omega)).mono fun _ h => h.1
  have writes : DataAccess permissions.writable
      (resultData (kept.length + n) + word kept.length + word n) 1 := by
    apply writableAt
    split at base <;> omega
  obtain ⟨v, call, back, still, keep⟩ :=
    zeroMove ((inputs.image.trace path).move inputs.size) pc link (by decide) regs.1.1.1.1
      (by decide) src₁ (dst₁.trans ten) (zero₁.trans twelve) legible writes
  have regs₁ : Moved r v.regs (resultData (kept.length + n) + word kept.length) code.length
      idx n removed :=
    ⟨regs.1.keep fun j hj => keep j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
      omega), (keep 9 (by decide)).trans regs.2⟩
  have heap₁ : v.mem = u.mem := still.trans mem
  have mapped₁ : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete v.mem :=
    heap₁.symm ▸ inputs.mapped
  obtain ⟨w, store, at', regs₂, old, mem₂⟩ :=
    storeCount mapped₁ ex regs₁ (by rw [heap₁]; exact count) (by omega) bound src limit
  rw [← back] at store
  rw [heap₁] at mem₂
  have frame₂ : Framed u.mem w.mem resultObject 32 := by
    rw [mem₂]
    exact frameStore (off := 28) (by decide) (by decide) fun _ _ _ => rfl
  have count₂ : readLE w.mem (deleteFrame + 100) 4 = word (codeCount (kept.length + n)) := by
    rw [mem₂]
    exact read_storeWord _ _ (by omega)
  have same₂ : Inner u.mem w.mem := .object frame₂ (by decide)
  have run₂ : Steps s w := ((start.append path).trans (.shift call)).append store
  have finish : ∃ t, CheckedTrace permissions w t ∧ t.pc = coreRV64FindAndDeleteBase + 198 ∧
      Regs r t.regs code.length (idx + n) (kept.length + n) removed ∧
      Core.Copy.Prefix w.mem t.mem (codeAt code.length idx)
        (resultData (kept.length + n) + word kept.length) n n := by
    by_cases zero : n = 0
    · subst zero
      exact ⟨w, .refl, at', ⟨regs₂.1.1, old⟩, Core.Copy.start⟩
    rw [ite_eq_right zero] at at'
    have mapped₂ := store.mapped mapped₁ ex.2
    obtain ⟨t, tail, done, regs, copied⟩ :=
      copyPending mapped₂ ex regs₂ (Nat.pos_of_ne_zero zero) count₂ src limit bound
    rw [← at'] at tail
    exact ⟨t, tail, done, regs, copied⟩
  obtain ⟨t, tail, done, regs₃, copied⟩ := finish
  have same₃ : Inner w.mem t.mem := by
    by_cases small : kept.length + n ≤ 28
    · intro a k _ y _
      have gap := y.storeField kept.length n (by omega)
      rw [show resultObject = resultData (kept.length + n) from (ite_eq_left small).symm] at gap
      exact copied.1 a k gap
    refine .buffer (off := kept.length) (width := n) ?_ (by omega)
    rw [show resultBuffer = resultData (kept.length + n) from (ite_eq_right small).symm]
    exact copied.1
  have inner := same₂.trans same₃
  have field : (deleteFrame + 100).toNat = 29940 := rfl
  have object : resultObject.toNat = 29912 := rfl
  have pointer : (deleteFrame + 80).toNat = 29920 := rfl
  have away₃ {p : Word} {k : Nat} (hi : p.toNat + k ≤ 29944)
      (lo : 28 < kept.length + n ∨ 29940 ≤ p.toNat) :
      DisjointRead (resultData (kept.length + n) + word kept.length) n p k := by
    apply away
    split at base <;> omega
  refine ⟨t, run₂.append tail, ⟨done, inputs.after inner.reads, savedInner saved inner, ?_,
    locals.inner inner, ⟨?_, ?_, ?_⟩⟩, same.trans inner.reads⟩
  · rwa [List.length_append, width]
  · rw [List.length_append, width, copied.1 _ _ (away₃ (by omega) (by omega)), count₂]
  · rw [List.length_append, width]
    intro large
    obtain ⟨ptr, cap, covers, small, room⟩ := external large
    refine ⟨?_, cap, covers, small, ?_⟩
    · rw [copied.1 _ _ (away₃ (by omega) (by omega)), mem₂]
      exact (DisjointRead.read_field u.mem deleteFrame 100 72 _ 4 8 (by decide)).trans ptr
    rw [copied.1 _ _ (away₃ (by omega) (by omega)), mem₂]
    exact (DisjointRead.read_field u.mem deleteFrame 100 80 _ 4 4 (by decide)).trans room
  have place : ∀ i, i < kept.length + n →
      (resultData (kept.length + n) + word i).toNat = (resultData (kept.length + n)).toNat + i := by
    intro i hi
    rw [BitVec.toNat_add, word_toNat (by omega), Nat.mod_eq_of_lt]
    split at base <;> omega
  have joined := rangeAppend (heap := t.mem) (tail := codeSlice code idx n) bytes
    (by rw [width]; split at base <;> omega) (by rw [width]; omega) ?_ ?_
  · rwa [List.length_append, width] at joined ⊢
  · intro i hi
    have here := place i (by omega)
    apply KeyHash.byte_of_read
    refine (copied.1 _ _ (away ?_)).trans ?_
    · omega
    rw [mem₂]
    apply DisjointRead.read_store
    apply away
    split at base <;> omega
  intro i hi
  rw [width] at hi
  rw [copied.2 i hi, ← codeAt_add]
  refine ((inputs.after same₂.reads).code.bytes.contents (idx + i) (by omega)).trans ?_
  simp only [codeSlice, List.getElem_take, List.getElem_drop]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
