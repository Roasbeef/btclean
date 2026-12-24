import BtcLean.Impl.ISA.X86.ScriptHashCopy

/-!
  # The copy of the script stack on x86-64

  After the unlocking script VerifyScript copies the stack. It needs the
  copy to run a redeem script.

  Checked claims:
  * The copy has the contents of the stack, and the stack is unchanged.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out out' new pc : Word} {R : VerifyCall}
  {mine temp more rs os : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals news : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- The registers between two steps of VerifyScript. -/
def VerifySite (fs : Word) (R : VerifyCall) (pc : Word) (v : State) : Prop :=
  v.pc = pc ∧ v.fsBase = fs ∧ v.directionFlag = false ∧ v.regs 4 = R.sp ∧
  v.regs 5 = R.sp + 752#64 ∧ v.regs 15 = R.err

/-- Steps in the frame and in the temporary blocks keep both stacks. -/
theorem VerifyStage.resume
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R)
    (keep : H.Keeps (rs ++ spots R.sp os) m heap) (own : ∀ r ∈ rs, ∃ b ∈ temp, Part r b)
    (gap : ∀ o ∈ os, ∀ z ∈ vectorSlots, SlotsApart o z)
    (fit : ∀ o ∈ os, (o.1 + 67648#64).toNat + o.2 ≤ 68416) {j : Nat}
    (state : VerifyState H S base start R mine j heap news
      (verifyBlocks out cap rows out' cap' rows' more)) :
    VerifyStage H S base start R mine j heap news out cap rows out' cap' rows' more := by
  have inner {r : Word × Nat} (mem : r ∈ spots R.sp os) : Part r S :=
    (R.slots fit r mem).trans fixed.frame.inside
  have listed {b : Word × Nat} (mem : b ∈ stackBlocks out cap rows ++ stackBlocks out' cap' rows') :
      b ∈ verifyBlocks out cap rows out' cap' rows' temp := by
    simp only [verifyBlocks, List.mem_append] at mem ⊢
    tauto
  refine h.after fixed keep (fun r mem z mem' => ?_) (fun r mem b mem' => ?_) state.cells
    state.work state.trail
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨b, mem, part⟩ := own r mem
      have part' : Part z S := (R.slots (os := vectorSlots) (by decide) z mem').trans
        fixed.frame.inside
      exact (h.away part' b (by simp [verifyBlocks, mem])).symm.mono part
    · exact spots_apart gap r mem z mem'
  · rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨c, mem, part⟩ := own r mem
      have pairs := (List.pairwise_append.mp h.work.apart).1
      rw [verifyBlocks, ← List.append_assoc] at pairs
      exact ((List.pairwise_append.mp pairs).2.2 b mem' c mem).symm.mono part
    · exact h.away (inner mem) b (listed mem')

/-- The slots that the copy changes. -/
def copySlots : List (Word × Nat) := [(24#64, 4), (32#64, 16), (144#64, 24)]

/-- The variables after the copy. -/
def copyCells (out : Word) (n : Nat) : List (Word × Nat × Word) :=
  [(24#64, 4, 1), (32#64, 8, out + word (24 * n)), (40#64, 8, word (24 * n))]

/-- More variables above the scratch space. -/
theorem Above.append (h : Above vals) (g : Above news) : Above (vals ++ news) := by
  intro z mem
  rw [cellSlots, List.map_append, List.mem_append] at mem
  exact mem.elim (h z) (g z)

/-- A list of variables without the last ones. -/
theorem VerifyStage.forget
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (sub : ∀ v ∈ news, v ∈ vals) :
    VerifyStage H S base start R mine k m news out cap rows out' cap' rows' temp :=
  { h with cells := fun v mem => h.cells v (sub v mem) }

/-- The variables of the copy lie above the scratch space. -/
private theorem copyAbove (n : Nat) : Above (copyCells out n) := by
  intro z mem
  simp only [copyCells, cellSlots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with rfl | rfl | rfl <;> decide

/-- An empty stack has no blocks. -/
theorem noBlocks : stackBlocks 0#64 0 [] = [] := rfl

/-- A store of the old value changes nothing. -/
private theorem store_same {a v : Word} (old : readLE m a 8 = v) : storeLE 8 m a v = m := by
  funext x
  by_cases inside : (x - a).toNat < 8
  · simp only [storeLE, ite_eq_left inside, ← old, readLE_byte m a (by decide) inside]
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  · simp only [storeLE, ite_eq_right inside]

/-- The stack is copied. -/
theorem copyStack (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine (k + rows.length + 1) u.mem vals out cap rows 0 0 [] [])
    (above : Above vals) (gap : ∀ o ∈ copySlots, ∀ z ∈ cellSlots vals, SlotsApart o z)
    (flags : (88#64, 4, R.flags) ∈ vals) (on : R.flags &&& 1#64 = 1)
    (pc : u.pc = verifyEntry + 324) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = R.sp + 18446744073709551600#64) (frame : u.regs 5 = R.sp + 752#64)
    (r15 : u.regs 15 = R.err) (value : u.regs 0 = 1)
    (next : ∀ v new cap' copies, VerifySite fs R (verifyEntry + 408) v →
      copies.map StackRow.bytes = rows.map StackRow.bytes →
      VerifyStage H S base start R mine k v.mem (vals ++ [(24#64, 4, 1)]) out cap rows new cap'
        copies [] → Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room := fixed.frame.room fixed.ses (by decide)
  have fits := h.stack.fits
  have small := h.stack.small
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, r15T, r3, r14, keep, cells⟩ := firstPassed (f := f)
    (fs := fsU) linked room top frame value (h.cells _ flags) on h.stack.first
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.stack.last)
    (le_trans fits small)
  have dfT := path.direction.trans df
  have kept := h.cells.changes keep (spots_apart fun o mem z mem' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact gap _ (by decide) z mem'
    · exact gap _ (by decide) z mem')
  have h1 := h.changes (news := vals ++ copyCells out rows.length) fixed keep
    (by decide) (by decide) fun v mem => (List.mem_append.mp mem).elim (kept v) (cells v)
  refine .code path ?_
  by_cases none : rows.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp none
    simp only [List.length_nil, ↓reduceIte] at pcT
    obtain ⟨pcV, rV, fV, mV, fsV⟩ := t
    dsimp only at *
    subst pcT tlsT
    obtain ⟨-, w, path', pcW, tlsW, regs, same⟩ := copyEmpty (f := fV) (fs := fsV)
      (fixed.linked.work fixed.ses h1.work) room frameT r14
    rw [store_same (by simpa [BitVec.add_assoc, word] using h1.copy.last)] at same
    refine .code path' (next w 0 0 [] ⟨pcW, tlsW, path'.direction.trans dfT,
      (regs 4).trans topT, (regs 5).trans frameT, (regs 15).trans (r15T.trans r15)⟩ rfl ?_)
    rw [same]
    exact h1.fewer.forget (by simp [copyCells]; tauto)
  have pos : 0 < 24 * rows.length := by omega
  have all := above.append (copyAbove (out := out) rows.length)
  simp only [none, ↓reduceIte] at pcT
  obtain ⟨pcV, rV, fV, mV, fsV⟩ := t
  dsimp only at *
  subst pcT tlsT
  have size := h1.cells (40#64, 8, word (24 * rows.length)) (by simp [copyCells])
  obtain ⟨-, t, path, call, count⟩ := copyOuter (f := fV) (fs := fsV)
    (fixed.linked.work fixed.ses h1.work) room topT frameT size (by omega)
  have dfV := path.direction.trans dfT
  refine .code path ?_
  have s2 := h1.state.call fixed call all.link fun z mem => (all z mem).2.2
  have link : H.Keeps ([] ++ spots R.sp [(18446744073709551608#64, 8)]) mV t.mem :=
    .changes (linkChanges call) fun r mem => h1.work.owned ⟨S, List.mem_cons_self,
      (R.slots (os := [(18446744073709551608#64, 8)]) (by decide) r mem).trans
        fixed.frame.inside⟩
  have h2 := h1.resume (rs := []) fixed link (by simp) (by decide) (by decide) s2
  refine s2.create fixed all call dfV (by decide) count pos (by unfold heapLimit; omega)
    fun v site some keepV stateV => ?_
  have h3 := h2.resume (rs := []) (os := scratchSlots)
    (more := [(v.regs 0, 24 * rows.length)]) fixed keepV (by simp) (by decide) (by decide)
    (stateV.perm (by
      simpa [verifyBlocks, noBlocks] using (List.perm_append_singleton _ _).symm))
  obtain ⟨pcW, rW, fW, mW, fsW⟩ := v
  obtain ⟨pcE, topW, keptW, tlsW, dfW⟩ := site
  dsimp only at *
  subst pcE tlsW
  rw [calleeSaved_all] at keptW
  obtain ⟨k3, k5, -, -, k14, k15⟩ := keptW
  obtain ⟨-, w, path', pcX, tlsX, x13, x14, regs, same⟩ := copyOpen (f := fW) (fs := fsW)
    (fixed.linked.work fixed.ses h3.work) (fixed.frame.room fixed.ses (by decide))
    (k5.trans frameT) (k3.trans r3) (h3.cells (32#64, 8, out + word (24 * rows.length))
      (by simp [copyCells])) pos (by omega)
  refine .code path' ?_
  have h4 : CopyState H S base start R mine (k + rows.length) w.mem
      (vals ++ copyCells out rows.length) out cap rows (rW 0) [] [] := by
    refine ⟨?_, same.symm ▸ h3.stack, fun i lt => absurd lt (Nat.not_lt_zero _),
      Nat.zero_le _, rfl⟩
    have := h3.state
    rw [same]
    simpa [copyBlocks, verifyBlocks, noBlocks, rowBlocks] using this
  refine copyLoop fixed h4 (by simp) (by omega) all (by simp [copyCells])
    ⟨pcX, tlsX, path'.direction.trans dfW, (regs 4 (by decide) (by decide)).trans topW,
      (regs 5 (by decide) (by decide)).trans (k5.trans frameT),
      (regs 15 (by decide) (by decide)).trans (k15.trans (r15T.trans r15)),
      ((regs 3 (by decide) (by decide)).trans (k3.trans r3)).trans (by simp [word]),
      x13.trans (by simp [word]), x14⟩ h.short fun v copies site count h5 => ?_
  have linked5 := fixed.linked.work fixed.ses h5.state.work
  obtain ⟨pcE, tlsE, dfE, topE, frameE, r15E, -, -, r14E⟩ := site
  obtain ⟨pcY, rY, fY, mY, fsY⟩ := v
  dsimp only at *
  subst pcE tlsE
  obtain ⟨-, w, path6, pc6, tls6, regs6, keep6, cells6⟩ := copyDone (f := fY) (fs := fsY)
    linked5 (fixed.frame.room fixed.ses (by decide)) frameE r14E
    (h5.state.cells (40#64, 8, word (24 * rows.length)) (by simp [copyCells]))
  have own6 : H.Keeps ([] ++ spots R.sp [(144#64, 24)]) mY w.mem :=
    .changes keep6 fun r mem => h5.state.work.owned ⟨S, List.mem_cons_self,
      (R.slots (os := [(144#64, 24)]) (by decide) r mem).trans fixed.frame.inside⟩
  obtain ⟨stack6, copied6⟩ := h5.still fixed own6 (by decide) (by decide)
  have s6 := h5.state.changes (rs := []) (os := [(144#64, 24)]) fixed keep6 (by simp) (by decide)
    (h5.state.kept (rs := []) (os := [(144#64, 24)]) fixed own6 (by simp) (by
      intro o mem z mem'
      rw [cellSlots, List.map_append, List.mem_append] at mem'
      obtain rfl := List.mem_singleton.mp mem
      rcases mem' with mem' | mem'
      · exact gap _ (by decide) z mem'
      · simp only [copyCells, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at mem'
        rcases mem' with rfl | rfl | rfl <;> decide) fun z mem => (all z mem).2.2)
  have same : copies.map StackRow.bytes = rows.map StackRow.bytes := by
    rw [h5.same, count, List.take_length]
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells6
  obtain ⟨c1, c2, c3⟩ := cells6
  have order : (copyBlocks out cap rows (rW 0) copies []) =
      verifyBlocks out cap rows (rW 0) rows.length copies [] := by
    simp [copyBlocks, verifyBlocks, stackBlocks, blocks_some (show 24 * rows.length ≠ 0 by omega)]
  rw [order] at s6
  refine .code path6 (next w (rW 0) rows.length copies ⟨pc6, tls6, path6.direction.trans dfE,
    (regs6 4 (by decide) (by decide)).trans topE, (regs6 5 (by decide) (by decide)).trans frameE,
    (regs6 15 (by decide) (by decide)).trans r15E⟩ same ?_)
  refine VerifyStage.forget (vals := vals ++ copyCells out rows.length) ⟨s6.cells, stack6,
    ⟨c1, ?_, ?_, count.le, by omega, ⟨fun eq => absurd eq none, fun eq => absurd eq some⟩,
      copied6⟩, h.short, fun row mem => ?_, s6.work, s6.trail⟩ ?_
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd, count] using c2
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using c3
  · obtain ⟨row', mem', eq⟩ := List.mem_map.mp (same ▸ List.mem_map_of_mem mem)
    rw [← eq]
    exact h.short row' mem'
  · simp [copyCells]
    tauto


end BtcLean.Impl.ISA.X86.ScriptHash
