import BtcLean.Impl.ISA.CoreTapscriptImages
import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.CheckSigReader
import BtcLean.Script.OpSuccess

/-!
  # Core's test for OP_SUCCESS on x86-64

  Checked claims:
  * The low byte of the result is one for the opcodes that BIP342 lists.
  * The function writes only to the stack below its return address.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard back q : Word} {r : Nat → Word} {f : Flags}
  {op : Nat}

/-- The function is mapped and executable. -/
def TestLinked (p : Permissions) (m : Memory) : Prop :=
  Mapped coreAMD64IsOpSuccessBase coreAMD64IsOpSuccess m ∧
    UserSpan p.executable coreAMD64IsOpSuccessBase coreAMD64IsOpSuccess.size

/-- The store of the stack guard preserves the function. -/
private theorem TestLinked.stored (h : TestLinked p m) (room : StackRoom p 67632 176 0 sp)
    {v : Word} : TestLinked p (storeLE 8 m (sp + 18446744073709551592#64) v) :=
  have keep : Changes [(sp + 18446744073709551592#64, 8)] m
    (storeLE 8 m (sp + 18446744073709551592#64) v) := storeLE_changes
  ⟨keep.mapped (fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact (room.store _ 8 (by decide)).apart h.2) h.1, h.2⟩

/-- The slot of the stack guard and the return address. -/
def testSlots : List (Word × Nat) := [(18446744073709551584#64, 32)]

/-- The test for a value above `k`. -/
private theorem above {n k : Nat} (small : n < 2 ^ 64) (bound : k < 2 ^ 64) :
    (!(decide ((word n).toNat < (word k).toNat) || word n == word k)) = decide (k < n) := by
  rw [Counts.value small]
  exact (congrArg (!·) (Counts.upTo small bound)).trans (by
    rw [Bool.eq_iff_iff]
    simp)

/-- What the code computes for an opcode above 153. -/
private def highBits (x : Word) : Word := 0#64 &&& ~~~255#64 ||| if
  (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
    (BitVec.truncate 32 (x + 18446744073709551429#64))))).toNat <
      (BitVec.zeroExtend 64 (BitVec.truncate 32 67#64)).toNat) ||
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (x + 18446744073709551429#64)))) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 67#64)) = true then 1#64
  else 0#64

/-- What the code computes for an opcode from 126 to 153. The constant has
one bit for each of them. -/
private def oneBit (x : Word) : Word := BitVec.zeroExtend 64 (BitVec.truncate 32 260151791#64) &&&
  ~~~255#64 ||| if (BitVec.zeroExtend 64 (BitVec.truncate 32 260151791#64)).getLsbD
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (x + 18446744073709551490#64))).toNat % 64) = true
  then 1#64 else 0#64

/-- The value of the opcodes above 153. -/
private theorem highValue : ∀ op < 256, 153 < op → (highBits (word op)).truncate 8 =
    if Script.isOpSuccess (UInt8.ofNat op) then 1#8 else 0#8 := by
  decide +kernel

/-- The value of the opcodes from 126 to 153. -/
private theorem bitValue : ∀ op < 256, 125 < op → op ≤ 153 → (oneBit (word op)).truncate 8 =
    if Script.isOpSuccess (UInt8.ofNat op) then 1#8 else 0#8 := by
  decide +kernel

/-- The other opcodes up to 125 are not in the list. -/
private theorem lowValue : ∀ op < 256, op ≤ 125 → ¬(op = 80 ∨ op = 98) →
    (0#64).truncate 8 = if Script.isOpSuccess (UInt8.ofNat op) then 1#8 else 0#8 := by
  decide +kernel

/-- The function returns. -/
private theorem testDone (linked : TestLinked p m) (room : StackRoom p 67632 176 0 sp)
    (top : r 4 = sp + 18446744073709551584#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard)
    (kept : readLE m (sp + 18446744073709551592#64) 8 = guard)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨coreAMD64IsOpSuccessBase + 70, r, f, m, fs⟩ (fun t =>
      t.pc = back ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      t.mem = m ∧ t.regs 0 = r 0) := by
  obtain ⟨linked, ex⟩ := linked
  x86_steps 2 linked ex room [top, canary, kept, link, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, by simp [calleeSaved]⟩

/-- The registers that the branches do not write. -/
private theorem others {a b c : Word} : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15],
    put (put (put r 0 a) 2 b) 0 c j = r j := by
  simp [put_apply]

/-- The same without the constant. -/
private theorem others2 {b c : Word} : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15],
    put (put r 2 b) 0 c j = r j := by
  simp [put_apply]

/-- The value for an opcode above 153, before the return. -/
private theorem highRun (linked : TestLinked p m) {x : Word}
    (arg : r 2 = x) (zero : r 0 = 0#64) :
    CheckedArrives p ⟨coreAMD64IsOpSuccessBase + 96, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64IsOpSuccessBase + 70 ∧ t.fsBase = fs ∧ t.mem = m ∧
      (∀ j ∈ [3, 4, 5, 12, 13, 14, 15], t.regs j = r j) ∧
      t.regs 0 = highBits x) := by
  obtain ⟨linked, ex⟩ := linked
  x86_steps 1 linked ex linked [arg, zero] 70
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, others2, rfl⟩

/-- The value for an opcode from 126 to 153, before the return. -/
private theorem bitRun (linked : TestLinked p m) {x : Word}
    (arg : r 2 = x) :
    CheckedArrives p ⟨coreAMD64IsOpSuccessBase + 55, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64IsOpSuccessBase + 70 ∧ t.fsBase = fs ∧ t.mem = m ∧
      (∀ j ∈ [3, 4, 5, 12, 13, 14, 15], t.regs j = r j) ∧
      t.regs 0 = oneBit x) := by
  obtain ⟨linked, ex⟩ := linked
  x86_steps 1 linked ex linked [arg] 70
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, others, rfl⟩

/-- The function up to the first test. -/
private theorem testStart (linked : TestLinked p m) (room : StackRoom p 67632 176 0 sp)
    (top : r 4 = sp + 18446744073709551608#64) (arg : r 7 = q) (small : op < 256)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (read : UserSpan p.readable q 4)
    (opcode : readLE m q 4 = word op) :
    CheckedArrives p ⟨coreAMD64IsOpSuccessBase, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64IsOpSuccessBase + 70 ∧ t.fsBase = fs ∧
      t.regs 4 = sp + 18446744073709551584#64 ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧
      t.mem = storeLE 8 m (sp + 18446744073709551592#64) guard ∧
      (t.regs 0).truncate 8 = if Script.isOpSuccess (UInt8.ofNat op) then 1 else 0) := by
  have whole := linked
  obtain ⟨linked, ex⟩ := linked
  rw [show coreAMD64IsOpSuccessBase = coreAMD64IsOpSuccessBase + 0 by decide]
  have low : ((word op).truncate 32).zeroExtend 64 = word op := Counts.low (by omega)
  x86_steps 1 linked ex room [top, arg, opcode, low, canary] 26
  have b80 : (word op == BitVec.zeroExtend 64 (BitVec.truncate 32 80#64)) = decide (op = 80) := by
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 80#64) = word 80 by decide]
    exact Counts.same (by omega) (by decide)
  have b98 : (word op == BitVec.zeroExtend 64 (BitVec.truncate 32 98#64)) = decide (op = 98) := by
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 98#64) = word 98 by decide]
    exact Counts.same (by omega) (by decide)
  have zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  by_cases first : op = 80 ∨ op = 98
  · have bits : ((if decide (op = 80) = true then 1#64 else 0#64) |||
        (r 1 &&& ~~~255#64 ||| if decide (op = 98) = true then 1#64 else 0#64) &&& 255#64) =
          1#64 := by
      rcases first with rfl | rfl
      · simp only [decide_true, ↓reduceIte, show decide (80 = 98) = false by decide,
          Bool.false_eq_true]
        bv_decide
      · simp only [decide_true, ↓reduceIte, show decide (98 = 80) = false by decide,
          Bool.false_eq_true]
        bv_decide
    have taken : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 1#64))) == 0#64) = true := by decide
    x86_steps 1 linked ex room [low, b80, b98, zero, BitVec.zero_and, BitVec.zero_or, bits, taken,
      ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
      rfl, ?_⟩
    rcases first with rfl | rfl
    · exact (by decide : (1#64).truncate 8 = if Script.isOpSuccess (UInt8.ofNat 80) then 1#8 else 0)
    · exact (by decide : (1#64).truncate 8 = if Script.isOpSuccess (UInt8.ofNat 98) then 1#8 else 0)
  · have bits : ((if decide (op = 80) = true then 1#64 else 0#64) |||
        (r 1 &&& ~~~255#64 ||| if decide (op = 98) = true then 1#64 else 0#64) &&& 255#64) =
          0#64 := by
      simp only [show op ≠ 80 by omega, show op ≠ 98 by omega, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      bv_decide
    have over : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 0#64))) == 0#64) = false := by decide
    x86_steps 1 linked ex room [low, b80, b98, zero, BitVec.zero_and, BitVec.zero_or, bits, over,
      Bool.false_eq_true, ↓reduceIte]
    have top153 : (!(decide ((word op).toNat <
        (BitVec.zeroExtend 64 (BitVec.truncate 32 153#64)).toNat) ||
          word op == BitVec.zeroExtend 64 (BitVec.truncate 32 153#64))) = decide (153 < op) := by
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 153#64) = word 153 by decide]
      exact above (by omega) (by decide)
    have top125 : (decide ((word op).toNat <
        (BitVec.zeroExtend 64 (BitVec.truncate 32 125#64)).toNat) ||
          word op == BitVec.zeroExtend 64 (BitVec.truncate 32 125#64)) = decide (op ≤ 125) := by
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 125#64) = word 125 by decide]
      rw [Counts.value (by omega)]
      exact Counts.upTo (by omega) (by decide)
    have whole := whole.stored (v := guard) room
    have keep : ∀ j ∈ calleeSaved, put (put (put (put (put (put (put r 4
        (sp + 18446744073709551584#64)) 2 (word op)) 0 guard) 0 0#64) 0
          (if decide (op = 80) = true then 1#64 else 0#64)) 1 (r 1 &&& ~~~255#64 |||
            if decide (op = 98) = true then 1#64 else 0#64)) 0 0#64 j = r j := by
      simp [calleeSaved, put_apply]
    by_cases high : 153 < op
    · x86_steps 1 linked ex room [low, top153, high, decide_true, ↓reduceIte]
      obtain ⟨canon, t, path, pc, tls, mem, regs, value⟩ := highRun (f := Flags.compare false
        (word op) 153#64) (fs := fs) (x := word op)
        (r := put (put (put (put (put (put (put r 4 (sp + 18446744073709551584#64)) 2 (word op)) 0
          guard) 0 0#64) 0 (if decide (op = 80) = true then 1#64 else 0#64)) 1 (r 1 &&& ~~~255#64
            ||| if decide (op = 98) = true then 1#64 else 0#64)) 0 0#64) whole rfl rfl
      refine ⟨canon, t, path, pc, tls, regs 4 (by decide), fun j saved => ?_, mem,
        value ▸ highValue op small high⟩
      rw [regs j (by simp only [calleeSaved, List.mem_cons] at saved ⊢; tauto)]
      exact keep j saved
    · by_cases less : op ≤ 125
      · x86_steps 2 linked ex room [low, top153, high, top125, less, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] 70
        exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, by simp [calleeSaved, put_apply],
          rfl, lowValue op small less first⟩
      · x86_steps 2 linked ex room [low, top153, high, top125, less, decide_false,
          Bool.false_eq_true, ↓reduceIte] 70
        obtain ⟨canon, t, path, pc, tls, mem, regs, value⟩ := bitRun (f := Flags.compare false
          (word op) 125#64) (fs := fs) (x := word op)
          (r := put (put (put (put (put (put (put r 4 (sp + 18446744073709551584#64)) 2 (word op)) 0
            guard) 0 0#64) 0 (if decide (op = 80) = true then 1#64 else 0#64)) 1 (r 1 &&& ~~~255#64
              ||| if decide (op = 98) = true then 1#64 else 0#64)) 0 0#64) whole rfl
        refine ⟨canon, t, path, pc, tls, regs 4 (by decide), fun j saved => ?_, mem,
          value ▸ bitValue op small (by omega) (by omega)⟩
        rw [regs j (by simp only [calleeSaved, List.mem_cons] at saved ⊢; tauto)]
        exact keep j saved

/-- A call of IsOpSuccess for the opcode at `q`. -/
theorem isOpSuccess {c : State} (linked : TestLinked p c.mem)
    (call : Calling sp fs r m coreAMD64IsOpSuccessBase back c) (df : c.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (room : StackRoom p 67632 176 0 sp)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 67632) (67632 + 176) (fs + 40#64) 8)
    (arg : c.regs 7 = q) (read : UserSpan p.readable q 4) (small : op < 256)
    (opcode : readLE c.mem q 4 = word op) :
    ∃ v, CheckedTrace p c v ∧ CallSite sp fs r back v ∧ Changes (spots sp testSlots) c.mem v.mem ∧
      (v.regs 0).truncate 8 = if Script.isOpSuccess (UInt8.ofNat op) then 1 else 0 := by
  have link := call.link
  obtain ⟨pc, r1, f, m1, fs1⟩ := c
  obtain ⟨rfl, rfl, -, top, kept⟩ := call
  dsimp only at *
  have top : r1 4 = sp + 18446744073709551608#64 := top.trans (BitVec.sub_eq_add_neg ..)
  rw [top] at link
  obtain ⟨-, t, path, pcT, tlsT, topT, keptT, memT, value⟩ := testStart (f := f) linked room top arg
    small tls rfl read opcode
  have reads : readLE t.mem (fs1 + 40#64) 8 = readLE m1 (fs1 + 40#64) 8 := by
    rw [memT, StackReads.foreign away _ (by decide)]
  have dfT := path.direction.trans df
  obtain ⟨pcU, r2, f2, m2, fs2⟩ := t
  dsimp only at *
  subst pcT tlsT memT
  obtain ⟨-, v, path2, pcV, tlsV, topV, keptV, memV, valueV⟩ := testDone (f := f2) (back := back)
    (linked.stored room) room topT tls reads (StackReads.eight ..) (by stack_reads; exact link) user
  refine ⟨v, path.trans path2, ⟨pcV, topV, fun j mem => ?_, tlsV, path2.direction.trans dfT⟩,
    ?_, ?_⟩
  · rw [keptV j mem, keptT j mem, kept j mem]
  · rw [memV]
    refine storeLE_changes.parts fun q mem => ⟨_, List.mem_singleton_self _, ?_⟩
    obtain rfl := List.mem_singleton.mp mem
    exact Part.offsets (by decide)
  · rw [valueV, value]

end BtcLean.Impl.ISA.X86.CoreTapscript
