import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteRoom

/-!
  # Appending the unread suffix after a deletion

  The final append moves an empty suffix, stores the new size and copies
  the unread bytes. Afterwards the local object holds the whole result.

  Checked claims:
  * Roomy.join leaves the kept bytes followed by the unread ones.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access executable readable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame codeObject DeleteSaved codeCount read_storeWord zeroMove writableAt)
open scoped KeyHash ForwardCopy

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {idx n len size removed : Nat} {dst : Word}
  {script code pattern kept : List UInt8} {data : Word} {s t u : State}

/-- The routine passes an empty suffix to the linked library move. -/
theorem askFinal
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Tail r q size idx n removed) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 582, q, m⟩ (fun t =>
      t.pc = coreRV64MemmovePLTBase ∧ t.regs 1 = coreRV64FindAndDeleteBase + 592 ∧
      Tail r t.regs size idx n removed ∧ t.regs 20 = q 20 ∧ t.regs 11 = q 20 ∧
      t.regs 10 = q 10 ∧ t.regs 12 = q 12 ∧ t.mem = m) := by
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simpa (config := { decide := true }) only [Tail, put_apply, ↓reduceIte] using regs

/-- The registers of the byte copy, without its length. -/
def Copying (r q : Nat → Word) (size idx removed : Nat) : Prop :=
  (q 2 = deleteFrame ∧ q 3 = r 3 ∧ q 4 = r 4 ∧ q 24 = codeObject) ∧
    q 8 = codeAt size idx ∧ q 19 = word removed ∧ q 23 = codeAt size size

/-- The new tagged size is stored before the first byte is copied. -/
theorem storeFinal
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Tail r q size idx n removed)
    (count : readLE m (deleteFrame + 100) 4 = word (codeCount len - n))
    (fit : n ≤ len) (bound : len ≤ 10000) (src : idx + n = size) (limit : size ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 592, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + (if n = 0 then 624 else 604) ∧
      Copying r t.regs size idx removed ∧ t.regs 20 = q 20 ∧ t.regs 9 = word n ∧
      t.regs 18 = word (codeCount len) ∧
      t.mem = storeLE 4 m (deleteFrame + 100) (word (codeCount len))) := by
  obtain ⟨⟨top, gp, tp, obj⟩, cur, found, stop, wide, low⟩ := regs
  have total : len ≤ codeCount len ∧ codeCount len ≤ len + 29 := by
    unfold codeCount
    split <;> omega
  have same : (codeAt size size == codeAt size idx) = decide (n = 0) := by
    have one := codeAt_toNat limit (le_refl size)
    have two := codeAt_toNat limit (by omega : idx ≤ size)
    by_cases zero : n = 0
    · obtain rfl : idx = size := by omega
      simp [zero]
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
  rw [stop, cur, same]
  refine ⟨_, .refl, ?_, ⟨⟨top, gp, tp, obj⟩, cur, found, stop⟩, rfl, wide, rfl, rfl⟩
  by_cases zero : n = 0 <;> simp [zero]

/-- The byte loop copies the unread bytes and reloads the stored size. -/
theorem copyFinal
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Copying r q size idx removed) (at' : q 20 = resultData (len + n) + word len)
    (wide : q 9 = word n) (pos : 0 < n)
    (count : readLE m (deleteFrame + 100) 4 = word (codeCount (len + n)))
    (src : idx + n ≤ size) (limit : size ≤ 10000) (fit : len + n ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 604, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 624 ∧ (∃ i, Copying r t.regs size i removed) ∧
      t.regs 18 = word (codeCount (len + n)) ∧
      Core.Copy.Prefix m t.mem (codeAt size idx) (resultData (len + n) + word len) n n) := by
  obtain ⟨read, write, gap, place⟩ := copyBounds src limit fit
  have data := resultData_toNat (len + n)
  have ready : CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 604, q, m⟩ (fun t =>
      t.pc = coreRV64FindAndDeleteBase + 606 ∧ Copying r t.regs size idx removed ∧
      t.regs 20 = resultData (len + n) + word len ∧
      t.regs 9 = resultData (len + n) + word len + word n ∧ t.mem = m) := by
    rv_block mapped 606
    refine ⟨_, .refl, rfl, ?_, at', ?_, rfl⟩
    · simpa (config := { decide := true }) only [Copying, put_apply, ↓reduceIte] using regs
    change q 9 + q 20 = _
    rw [BitVec.add_comm, at', wide, BitVec.add_assoc]
  obtain ⟨v, first, site, held, cur, stop, mem⟩ := ready
  obtain ⟨w, run, pc, copied, reached, _, keep⟩ := ForwardCopy.run
    (fromReg := 8) (toReg := 20) (tmp := 15) (limit := 9)
    (pc := coreRV64FindAndDeleteBase + 606) (done := coreRV64FindAndDeleteBase + 622)
    (r := v.regs) mapped ex read write gap pos (by omega) held.2.1 cur stop (by decide)
    (by rv_copy_step ex)
  rw [← site, ← mem] at run
  obtain ⟨⟨top, gp, tp, obj⟩, _, found, last⟩ := held
  rw [← codeAt_add] at reached
  have after : Copying r w.regs size (idx + n) removed :=
    ⟨⟨(keep 2 (by decide)).trans top, (keep 3 (by decide)).trans gp,
      (keep 4 (by decide)).trans tp, (keep 24 (by decide)).trans obj⟩, reached,
      (keep 19 (by decide)).trans found, (keep 23 (by decide)).trans last⟩
  have total : codeCount (len + n) < 2 ^ 31 := by
    unfold codeCount
    split <;> omega
  have field : (deleteFrame + 100).toNat = 29940 := rfl
  have stored : readLE w.mem (deleteFrame + 100) 4 = word (codeCount (len + n)) := by
    refine (copied.1 _ _ (away ?_)).trans count
    split at data <;> omega
  have mapped₁ := run.mapped (first.mapped mapped ex.2) ex.2
  have finish : CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 622, w.regs, w.mem⟩
      (fun t => t.pc = coreRV64FindAndDeleteBase + 624 ∧
        Copying r t.regs size (idx + n) removed ∧
        t.regs 18 = word (codeCount (len + n)) ∧ t.mem = w.mem) := by
    rv_block mapped₁ 624
    rw [after.1.1, stored, Tokenizer.extend_small total]
    refine ⟨access (by decide), _, .refl, rfl, ?_, rfl, rfl⟩
    simpa (config := { decide := true }) only [Copying, put_apply, ↓reduceIte] using after
  obtain ⟨t, tail, done, regs, size', heap⟩ := finish
  rw [← pc] at tail
  exact ⟨t, first.trans (run.trans tail), done, ⟨_, regs⟩, size', heap ▸ copied⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The local object holds the complete result of the deletion. -/
structure Joined (script code pattern result : List UInt8) (data : Word) (r : Nat → Word)
    (removed : Nat) (s : State) : Prop where
  /-- Control is at the test of the caller's old storage. -/
  pc : s.pc = coreRV64FindAndDeleteBase + 624
  /-- Both arguments and the linked image are intact. -/
  inputs : Inputs script code pattern data s.mem
  /-- The caller's registers can be restored. -/
  saved : DeleteSaved r s.mem
  /-- The registers name the caller's object and the match count. -/
  regs : ∃ i, Copying r s.regs code.length i removed
  /-- The new tagged size is also in a register. -/
  size : s.regs 18 = word (codeCount result.length)
  /-- The local object holds the result. -/
  result : Kept result s.mem

/-- The unread bytes follow the kept bytes in the local object. -/
theorem Roomy.join (h : Roomy script code pattern kept data r idx n removed s)
    (src : idx + n = code.length) (bound : kept.length + n ≤ 10000) :
    ∃ t, Steps s t ∧ Joined script code pattern (kept ++ code.drop idx) data r removed t ∧
      Reads s.mem t.mem := by
  have ex := executable .findAndDelete (by decide +kernel)
  obtain ⟨⟨site, tail, dst, dst₀, zero₀⟩, inputs, saved, count, external, bytes⟩ := h
  have limit := inputs.code.bound
  have width : (code.drop idx).length = n := by
    rw [List.length_drop]
    omega
  have two := copyBounds (le_of_eq src) limit bound
  have base := resultData_toNat (kept.length + n)
  obtain ⟨a, path, pc, link, regs, dst₁, src₁, end₁, zero₁, mem⟩ :=
    askFinal inputs.mapped ex tail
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
    zeroMove ((inputs.image.trace path).move inputs.size) pc link (by decide) regs.1.1
      (by decide) (src₁.trans dst) (end₁.trans dst₀) (zero₁.trans zero₀) legible writes
  have heap₁ : v.mem = s.mem := still.trans mem
  have regs₁ : Tail r v.regs code.length idx n removed :=
    regs.keep fun j hj => keep j (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
      omega)
  have mapped₁ : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete v.mem :=
    heap₁.symm ▸ inputs.mapped
  obtain ⟨w, store, at', regs₂, dst₃, wide, old, mem₂⟩ :=
    storeFinal mapped₁ ex regs₁ (by rw [heap₁]; exact count) (by omega) bound src limit
  rw [← back] at store
  rw [heap₁] at mem₂
  have dst₄ : w.regs 20 = resultData (kept.length + n) + word kept.length :=
    ((dst₃.trans (keep 20 (by decide))).trans dst₁).trans dst
  have frame₂ : Framed s.mem w.mem resultObject 32 := by
    rw [mem₂]
    exact frameStore (off := 28) (by decide) (by decide) fun _ _ _ => rfl
  have total : codeCount (kept.length + n) < 2 ^ 31 := by
    unfold codeCount
    split <;> omega
  have count₂ : readLE w.mem (deleteFrame + 100) 4 = word (codeCount (kept.length + n)) := by
    rw [mem₂]
    exact read_storeWord _ _ (by omega)
  have same₂ : Inner s.mem w.mem := .object frame₂ (by decide)
  have run₂ : Steps s w := ((Steps.checked path).trans (.shift call)).append store
  have finish : ∃ t, CheckedTrace permissions w t ∧ t.pc = coreRV64FindAndDeleteBase + 624 ∧
      (∃ i, Copying r t.regs code.length i removed) ∧
      t.regs 18 = word (codeCount (kept.length + n)) ∧
      Core.Copy.Prefix w.mem t.mem (codeAt code.length idx)
        (resultData (kept.length + n) + word kept.length) n n := by
    by_cases zero : n = 0
    · subst zero
      exact ⟨w, .refl, at', ⟨_, regs₂⟩, old, Core.Copy.start⟩
    rw [ite_eq_right zero] at at'
    obtain ⟨t, tail, done, regs, size', copied⟩ :=
      copyFinal (store.mapped mapped₁ ex.2) ex regs₂ dst₄ wide (Nat.pos_of_ne_zero zero) count₂
        (le_of_eq src) limit bound
    rw [← at'] at tail
    exact ⟨t, tail, done, regs, size', copied⟩
  obtain ⟨t, tail, done, regs₃, size', copied⟩ := finish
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
  have object : resultObject.toNat = 29912 := rfl
  have field : (deleteFrame + 100).toNat = 29940 := rfl
  have pointer : (deleteFrame + 80).toNat = 29920 := rfl
  have away₃ {p : Word} {k : Nat} (hi : p.toNat + k ≤ 29944)
      (lo : 28 < kept.length + n ∨ 29940 ≤ p.toNat) :
      DisjointRead (resultData (kept.length + n) + word kept.length) n p k := by
    apply away
    split at base <;> omega
  have length : (kept ++ code.drop idx).length = kept.length + n := by
    rw [List.length_append, width]
  refine ⟨t, run₂.append tail, ⟨done, inputs.after inner.reads, savedInner saved inner, regs₃,
    by rw [length, size'], ⟨?_, ?_, ?_⟩⟩, inner.reads⟩
  · rw [length, copied.1 _ _ (away₃ (by omega) (by omega)), count₂]
  · rw [length]
    intro large
    obtain ⟨ptr, cap, covers, small, room⟩ := external large
    refine ⟨?_, cap, covers, small, ?_⟩
    · rw [copied.1 _ _ (away₃ (by omega) (by omega)), mem₂]
      exact (DisjointRead.read_field s.mem deleteFrame 100 72 _ 4 8 (by decide)).trans ptr
    rw [copied.1 _ _ (away₃ (by omega) (by omega)), mem₂]
    exact (DisjointRead.read_field s.mem deleteFrame 100 80 _ 4 4 (by decide)).trans room
  have place : ∀ i, i < kept.length + n →
      (resultData (kept.length + n) + word i).toNat = (resultData (kept.length + n)).toNat + i := by
    intro i hi
    rw [BitVec.toNat_add, word_toNat (by omega), Nat.mod_eq_of_lt]
    split at base <;> omega
  have joined := rangeAppend (heap := t.mem) (tail := code.drop idx) bytes
    (by rw [width]; split at base <;> omega) (by rw [width]; omega) ?_ ?_
  · rwa [length] at joined ⊢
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
  simp only [List.getElem_drop]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
