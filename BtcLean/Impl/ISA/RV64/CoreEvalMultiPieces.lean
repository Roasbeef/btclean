import BtcLean.Impl.ISA.ApartReads
import BtcLean.Impl.ISA.RV64.CoreEvalPieces
import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.X86.StackReads

/-!
  # The parts of the RV64 EvalScript code for CHECKMULTISIG

  The handler starts at +2060 and has its body at +10388. The cleanup is at
  +11990. The error exits lie elsewhere, and other opcodes share some of
  them.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

private def countRaw := isa_region coreRV64EvalScript 2060 164
private def bodyRaw := isa_region coreRV64EvalScript 10388 616
private def leaveRaw := isa_region coreRV64EvalScript 11102 64
private def inlineRaw := isa_region coreRV64EvalScript 11674 4
private def cleanRaw := isa_region coreRV64EvalScript 11990 222
private def freeRaw := isa_region coreRV64EvalScript 12500 14
private def truthRaw := isa_region coreRV64EvalScript 12858 32
private def earlyRaw := isa_region coreRV64EvalScript 14108 184
private def noneRaw := isa_region coreRV64EvalScript 14734 16
private def shortRaw := isa_region coreRV64EvalScript 15126 158
private def manyRaw := isa_region coreRV64EvalScript 15754 150

/-- The entry and the tests of the key count. -/
def countCode := countRaw.val

/-- The signature count, the copy of the script code, the removal of the
signatures and the walk. -/
def bodyCode := bodyRaw.val

/-- The exit for a bad key count and the exit that frees the script code. -/
def leaveCode := leaveRaw.val

/-- The start of the copy for a short script code. -/
def inlineCode := inlineRaw.val

/-- The removal of the operands, the test of the extra element and the answer. -/
def cleanCode := cleanRaw.val

/-- The release of the script code after an error. -/
def freeCode := freeRaw.val

/-- The answer true and the end of CHECKMULTISIGVERIFY. -/
def truthCode := truthRaw.val

/-- The exits for a bad signature count, an empty stack and tapscript. -/
def earlyCode := earlyRaw.val

/-- The way to the cleanup if no signature is required. -/
def noneCode := noneRaw.val

/-- The exits for a missing extra element and for missing signatures. -/
def shortCode := shortRaw.val

/-- The exits for too many opcodes, missing keys, a failed
CHECKMULTISIGVERIFY and a bad extra element. -/
def manyCode := manyRaw.val

/-- The parts of EvalScript that CHECKMULTISIG uses. -/
inductive Part where
  /-- The entry and the tests of the key count. -/
  | count
  /-- The signature count, the script code, the removal and the walk. -/
  | body
  /-- The exit for a bad key count and the exit that frees the script code. -/
  | leave
  /-- The start of the copy for a short script code. -/
  | inline
  /-- The removal of the operands and the answer. -/
  | clean
  /-- The release of the script code after an error. -/
  | free
  /-- The answer true and the end of CHECKMULTISIGVERIFY. -/
  | truth
  /-- The exits for a bad signature count, an empty stack and tapscript. -/
  | early
  /-- The way to the cleanup if no signature is required. -/
  | none
  /-- The exits for a missing extra element and for missing signatures. -/
  | short
  /-- The other exits. -/
  | many

/-- The offset of the part. -/
def Part.offset : Part → Nat
  | .count => 2060
  | .body => 10388
  | .leave => 11102
  | .inline => 11674
  | .clean => 11990
  | .free => 12500
  | .truth => 12858
  | .early => 14108
  | .none => 14734
  | .short => 15126
  | .many => 15754

/-- The linked address of the part. -/
def Part.base (k : Part) : Word := coreRV64EvalScriptBase + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Part.image : Part → Array (BitVec 8)
  | .count => countCode
  | .body => bodyCode
  | .leave => leaveCode
  | .inline => inlineCode
  | .clean => cleanCode
  | .free => freeCode
  | .truth => truthCode
  | .early => earlyCode
  | .none => noneCode
  | .short => shortCode
  | .many => manyCode

/-- Each part is a slice of the function. -/
private theorem Part.slice (k : Part) :
    ∃ n, k.offset + n ≤ coreRV64EvalScript.size ∧
      k.image = region coreRV64EvalScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, countRaw.property⟩
  · exact ⟨_, by decide +kernel, bodyRaw.property⟩
  · exact ⟨_, by decide +kernel, leaveRaw.property⟩
  · exact ⟨_, by decide +kernel, inlineRaw.property⟩
  · exact ⟨_, by decide +kernel, cleanRaw.property⟩
  · exact ⟨_, by decide +kernel, freeRaw.property⟩
  · exact ⟨_, by decide +kernel, truthRaw.property⟩
  · exact ⟨_, by decide +kernel, earlyRaw.property⟩
  · exact ⟨_, by decide +kernel, noneRaw.property⟩
  · exact ⟨_, by decide +kernel, shortRaw.property⟩
  · exact ⟨_, by decide +kernel, manyRaw.property⟩

/-- Every part starts at an instruction address. -/
private theorem Part.even (k : Part) : k.base.toNat % 2 = 0 := by cases k <;> decide

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem linked_part (h : Linked p m) (k : Part) :
    Mapped k.base k.image m ∧ TextAccess p k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .eval).1 _ _, ?_⟩
  rw [region_size fits]
  exact ⟨k.even, (h .eval).2.2.field k.offset n fits⟩

/-- A jump into another part goes on there. -/
theorem enterPart {pc : Word} {r : Nat → Word} {post : State → Prop} (k : Part)
    (j : Nat) (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → TextAccess p k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, m⟩ post) :
    CheckedArrives p ⟨pc, r, m⟩ post :=
  at_ ▸ next (linked_part h k).1 (linked_part h k).2

/-- A path that is already known ends the run. Its start may name the same
instruction in another way. -/
theorem joinPath {pc pc' : Word} {r : Nat → Word} {P Q : State → Prop}
    (h : CheckedArrives p ⟨pc, r, m⟩ P) (at_ : pc' = pc) (imp : ∀ t, P t → Q t) :
    CheckedArrives p ⟨pc', r, m⟩ Q := by
  subst at_
  obtain ⟨t, path, done⟩ := h
  exact ⟨t, path, imp t done⟩

/-- A path goes on from the state that another path reaches. -/
theorem seqPath {pc pc' : Word} {r : Nat → Word} {P Q : State → Prop}
    (h : CheckedArrives p ⟨pc, r, m⟩ P) (at_ : pc' = pc)
    (next : ∀ t, P t → CheckedArrives p t Q) : CheckedArrives p ⟨pc', r, m⟩ Q := by
  subst at_
  obtain ⟨t, path, done⟩ := h
  obtain ⟨u, path', done'⟩ := next t done
  exact ⟨u, path.trans path', done'⟩

/-- A slot of the frame lies in the stack of the function. -/
private theorem inStack (sp o : Word) :
    sp - BitVec.ofNat 64 65776 + (o + 65776#64) = sp + o := by
  rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- Changes of slots are changes of the stack of the function. -/
theorem inFrame {sp : Word} {os : List (Word × Nat)} {heap : Memory}
    (keep : Changes (StackBlock.spots sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520) :
    Changes [(sp - BitVec.ofNat 64 65776, 67520)] m heap := by
  refine keep.parts fun q mem => ?_
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  have := Part.at_ (s := (sp - BitVec.ofNat 64 65776, 67520)) (o.1 + 65776#64) o.2 (fit o own)
  rwa [inStack] at this

/-- What is apart from the stack is apart from each slot. -/
theorem slotApart {sp b : Word} {j : Nat}
    (clear : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 b j) (o : Word) (n : Nat)
    (fit : (o + 65776#64).toNat + n ≤ 67520) : DisjointRead (sp + o) n b j := by
  have := clear.storeField (o + 65776#64).toNat n fit
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, inStack] at this

/-- The same with the slot second. -/
theorem apartSlot {sp b : Word} {j : Nat}
    (clear : DisjointRead b j (sp - BitVec.ofNat 64 65776) 67520) (o : Word) (n : Nat)
    (fit : (o + 65776#64).toNat + n ≤ 67520) : DisjointRead b j (sp + o) n := by
  have := clear.field (o + 65776#64).toNat n fit
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, inStack] at this

/-- Show that a written chain of stack stores changes only the listed slots. -/
macro (name := slotChanges) "slot_changes" : tactic => `(tactic| repeat first
  | with_reducible exact Changes.refl
  | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
  | with_reducible refine X86.StackReads.spotTop ?_ (by decide))

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
