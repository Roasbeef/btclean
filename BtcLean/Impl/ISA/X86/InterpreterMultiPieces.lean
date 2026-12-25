import BtcLean.Impl.ISA.X86.InterpreterPieces

/-!
  # The parts of the x86-64 EvalScript code for CHECKMULTISIG

  The handler starts at +3502 and has its body at +15844. Some error exits
  are shared with other opcodes and lie elsewhere.

  Checked claims:
  * Every part is mapped and executable at its place in the function.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

private def countRaw := isa_region coreAMD64EvalScript 3502 238
private def bodyRaw := isa_region coreAMD64EvalScript 15844 456
private def cleanRaw := isa_region coreAMD64EvalScript 16300 508
private def walkRaw := isa_region coreAMD64EvalScript 16808 698
private def deepRaw := isa_region coreAMD64EvalScript 10286 88
private def keysRaw := isa_region coreAMD64EvalScript 8199 49
private def manyRaw := isa_region coreAMD64EvalScript 17643 44

/-- The entry and the tests of the key count. -/
def countCode := countRaw.val

/-- The signature count, the copy of the script code and the head of the
loop that removes signatures from it. -/
def bodyCode := bodyRaw.val

/-- The removal of the operands, the test of the extra element and the answer. -/
def cleanCode := cleanRaw.val

/-- The removal of one signature and the walk. -/
def walkCode := walkRaw.val

/-- The exits for an empty stack and for tapscript. -/
def deepCode := deepRaw.val

/-- The exit for a bad key count. -/
def keysCode := keysRaw.val

/-- The exit for too many opcodes. -/
def manyCode := manyRaw.val

/-- The parts of EvalScript that CHECKMULTISIG uses. -/
inductive Part where
  /-- The entry and the tests of the key count. -/
  | count
  /-- The signature count and the script code. -/
  | body
  /-- The removal of the operands and the answer. -/
  | clean
  /-- The removal of one signature and the walk. -/
  | walk
  /-- The exits for an empty stack and for tapscript. -/
  | deep
  /-- The exit for a bad key count. -/
  | keys
  /-- The exit for too many opcodes. -/
  | many

/-- The offset of the part. -/
def Part.offset : Part → Nat
  | .count => 3502
  | .body => 15844
  | .clean => 16300
  | .walk => 16808
  | .deep => 10286
  | .keys => 8199
  | .many => 17643

/-- The linked address of the part. -/
def Part.base (k : Part) : Word := coreAMD64EvalScriptBase + BitVec.ofNat 64 k.offset

/-- The bytes of the part. -/
def Part.image : Part → Array (BitVec 8)
  | .count => countCode
  | .body => bodyCode
  | .clean => cleanCode
  | .walk => walkCode
  | .deep => deepCode
  | .keys => keysCode
  | .many => manyCode

/-- Each part is a slice of the function. -/
private theorem Part.slice (k : Part) :
    ∃ n, k.offset + n ≤ coreAMD64EvalScript.size ∧
      k.image = region coreAMD64EvalScript k.offset n := by
  cases k
  · exact ⟨_, by decide +kernel, countRaw.property⟩
  · exact ⟨_, by decide +kernel, bodyRaw.property⟩
  · exact ⟨_, by decide +kernel, cleanRaw.property⟩
  · exact ⟨_, by decide +kernel, walkRaw.property⟩
  · exact ⟨_, by decide +kernel, deepRaw.property⟩
  · exact ⟨_, by decide +kernel, keysRaw.property⟩
  · exact ⟨_, by decide +kernel, manyRaw.property⟩

variable {p : Permissions} {m : Memory}

/-- Every part is mapped and executable. -/
theorem linked_part (h : Linked p m) (k : Part) :
    Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size := by
  obtain ⟨n, fits, eq⟩ := k.slice
  rw [eq]
  refine ⟨region_mapped (h .eval).1 _ _, ?_⟩
  rw [region_size fits]
  exact (h .eval).2.field k.offset n fits

/-- A jump into another part goes on there. -/
theorem enterPart {pc fs : Word} {r : Nat → Word} {f : Flags} {post : State → Prop} (k : Part)
    (j : Nat) (h : Linked p m) (at_ : pc = k.base + BitVec.ofNat 64 j)
    (next : Mapped k.base k.image m → UserSpan p.executable k.base k.image.size →
      CheckedArrives p ⟨k.base + BitVec.ofNat 64 j, r, f, m, fs⟩ post) :
    CheckedArrives p ⟨pc, r, f, m, fs⟩ post :=
  at_ ▸ next (linked_part h k).1 (linked_part h k).2

/-- A path that is already known ends the run. Its start may name the same
instruction in another way. -/
theorem joinPath {pc pc' fs : Word} {r : Nat → Word} {f : Flags} {P Q : State → Prop}
    (h : CheckedArrives p ⟨pc, r, f, m, fs⟩ P) (at_ : pc' = pc) (imp : ∀ t, P t → Q t) :
    CheckedArrives p ⟨pc', r, f, m, fs⟩ Q := by
  subst at_
  obtain ⟨user, t, path, done⟩ := h
  exact ⟨user, t, path, imp t done⟩

/-- A path goes on from the state that another path reaches. -/
theorem seqPath {pc pc' fs : Word} {r : Nat → Word} {f : Flags} {P Q : State → Prop}
    (h : CheckedArrives p ⟨pc, r, f, m, fs⟩ P) (at_ : pc' = pc)
    (next : ∀ t, P t → CheckedArrives p t Q) : CheckedArrives p ⟨pc', r, f, m, fs⟩ Q := by
  subst at_
  obtain ⟨user, t, path, done⟩ := h
  obtain ⟨-, u, path', done'⟩ := next t done
  exact ⟨user, u, path.trans path', done'⟩

/-- A slot of the frame lies in the stack of the function. -/
private theorem inStack (sp o : Word) :
    sp - BitVec.ofNat 64 65760 + (o + 65760#64) = sp + o := by
  rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- Changes of slots are changes of the stack of the function. -/
theorem inFrame {sp : Word} {os : List (Word × Nat)} {heap : Memory}
    (keep : Changes (StackBlock.spots sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    Changes [(sp - BitVec.ofNat 64 65760, 67616)] m heap := by
  refine keep.parts fun q mem => ?_
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  have := Part.at_ (s := (sp - BitVec.ofNat 64 65760, 67616)) (o.1 + 65760#64) o.2 (fit o own)
  rwa [inStack] at this

/-- What is apart from the stack is apart from each slot. -/
theorem slotApart {sp b : Word} {j : Nat}
    (clear : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 b j) (o : Word) (n : Nat)
    (fit : (o + 65760#64).toNat + n ≤ 67616) : DisjointRead (sp + o) n b j := by
  have := clear.storeField (o + 65760#64).toNat n fit
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, inStack] at this

/-- The same with the slot second. -/
theorem apartSlot {sp b : Word} {j : Nat}
    (clear : DisjointRead b j (sp - BitVec.ofNat 64 65760) 67616) (o : Word) (n : Nat)
    (fit : (o + 65760#64).toNat + n ≤ 67616) : DisjointRead b j (sp + o) n := by
  have := clear.field (o + 65760#64).toNat n fit
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, inStack] at this

end BtcLean.Impl.ISA.X86.Interpreter.Multi
