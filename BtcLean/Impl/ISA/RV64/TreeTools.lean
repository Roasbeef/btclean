import BtcLean.Impl.ISA.LegacyCheckImages
import BtcLean.Impl.ISA.RV64.ErrorCalls
import BtcLean.Impl.ISA.RV64.GoMove
import BtcLean.Impl.ISA.RV64.InterfaceEqual
import BtcLean.Impl.ISA.RV64.SchnorrCalls
import BtcLean.Impl.ISA.RV64.TaprootHash
import BtcLean.Impl.ISA.RV64.TreeCalls

/-!
  # The parts of the program that btcd's Taproot commitment check uses on RV64

  The check of a control block runs five functions of btcd. They call the
  allocator, the buffer methods, the tagged hash, the byte move, two
  comparisons and the curve arithmetic. This module lists the linked code, the
  constants and the contracts of those calls.

  Checked claims:
  * The parts serve a callee with more inputs.
  * Each trampoline reaches its function and keeps the argument registers.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code that the control block parser and the commitment check run or
enter. -/
def treeTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ParseControlBlockFieldsBase, btcdRV64ParseControlBlockFields),
    (btcdRV64VerifyTaprootLeafCommitmentBase, btcdRV64VerifyTaprootLeafCommitment),
    (btcdRV64TapscriptRootHashBase, btcdRV64TapscriptRootHash),
    (btcdRV64TapLeafHashBase, btcdRV64TapLeafHash),
    (btcdRV64TapBranchHashBase, btcdRV64TapBranchHash),
    (btcdRV64TapTweakHashBase, btcdRV64TapTweakHash),
    (btcdRV64TaprootOutputKeyBase, btcdRV64TaprootOutputKey),
    (btcdRV64TaprootOutputKeyFromTweakBase, btcdRV64TaprootOutputKeyFromTweak),
    (btcdRV64SchnorrParsePubKeyBase, btcdRV64SchnorrParsePubKey),
    (btcdRV64WriteVarBytesBase, btcdRV64WriteVarBytes),
    (btcdRV64BytesCompareTrampolineBase, btcdRV64BytesCompareTrampoline),
    (btcdRV64BytesCompareBase, btcdRV64BytesCompare),
    (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline),
    (btcdRV64MakeSliceBase, btcdRV64MakeSlice),
    (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline),
    (btcdRV64MemmoveBase, btcdRV64Memmove),
    (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline),
    (btcdRV64MemEqualBase, btcdRV64MemEqual),
    (btcdRV64InterfaceEqualTrampolineBase, btcdRV64InterfaceEqualTrampoline),
    (btcdRV64InterfaceEqualBase, btcdRV64InterfaceEqual),
    (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline), (btcdRV64ConvTBase, btcdRV64ConvT)]

/-- The constants that the commitment check or its callees read. -/
def treeConstants : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ByteTypeBase, btcdRV64ByteType), (btcdRV64ErrTweakRangeBase, btcdRV64ErrTweakRange),
    (btcdRV64ErrTweakInfinityBase, btcdRV64ErrTweakInfinity),
    (btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType),
    (btcdRV64ErrorStringITabBase, btcdRV64ErrorStringITab),
    (btcdRV64ErrorStringPointerTypeBase, btcdRV64ErrorStringPointerType)]

/-- The code, the constants and the services. -/
structure TreeTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) : Prop where
  /-- The parts that the signature hash uses as well. -/
  base : Tools p lib H e I start e fee most
  /-- The code. -/
  texts : ∀ t ∈ treeTexts, Linked p I start t
  /-- The constants. -/
  constants : ∀ t ∈ treeConstants, Constant p I start t
  /-- The tags. -/
  tags : ∀ k : TapTag, Constant p I start k.rv64.1 ∧ Constant p I start k.rv64.2
  /-- The slice of two hashes, their comparison and the key tweak. -/
  calls : TreeCalls p lib H e most fee
  /-- The byte move. -/
  moves : Moves p lib
  /-- The calls of the BIP340 package. -/
  keys : SchnorrCalls p lib H e most fee
  /-- The conversion of an error. -/
  errors : ErrorCalls p lib H e
  /-- The comparison of two errors uses 48 bytes of stack. -/
  deep : 48 ≤ e

variable {p : Permissions} {lib : Library} {H : GoHeap} {A : StackArea} {g : Word}
  {e fee most : Nat} {I J : Word → Prop} {start m : Memory}

/-- The parts serve a callee with more inputs. -/
theorem TreeTools.widen (h : TreeTools p lib H I start e fee most)
    (f : GoFrame p H A g I start m) :
    TreeTools p lib H (fun x => I x ∨ J x) m e fee most :=
  { h with
    base := h.base.widen f
    texts := fun t mem => (h.texts t mem).widen f
    constants := fun t mem => (h.constants t mem).widen f
    tags := fun k => ⟨(h.tags k).1.widen f, (h.tags k).2.widen f⟩ }

/-- The parts stay valid while the inputs do. -/
theorem TreeTools.now (h : TreeTools p lib H I start e fee most) (f : GoFrame p H A g I start m) :
    TreeTools p lib H I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

/-- The three words of a tag variable: the text, its length and its capacity. -/
theorem tag_words (k : TapTag) (tag : Constant p I start k.rv64.1) (f : GoFrame p H A g I start m) :
    (DataAccess p.readable k.rv64.1.1 8 ∧ DataAccess p.readable (k.rv64.1.1 + 8) 8 ∧
      DataAccess p.readable (k.rv64.1.1 + 16) 8) ∧ readLE m k.rv64.1.1 8 = k.rv64.2.1 ∧
      readLE m (k.rv64.1.1 + 8) 8 = word k.size ∧ readLE m (k.rv64.1.1 + 16) 8 = word k.size := by
  have loaded := tag.now f
  have read := tag.1
  cases k <;> dsimp only [TapTag.rv64, TapTag.size] at loaded read ⊢ <;>
  · refine ⟨⟨⟨by decide, by simpa using read.field 0 8 (by decide)⟩,
      ⟨by decide, read.field 8 8 (by decide)⟩, ⟨by decide, read.field 16 8 (by decide)⟩⟩, ?_, ?_,
      ?_⟩
    · simpa using (Text.readText (by decide) loaded 0 8 (by decide)).trans (by decide +kernel)
    · exact (Text.readText (by decide) loaded 8 8 (by decide)).trans (by decide +kernel)
    · exact (Text.readText (by decide) loaded 16 8 (by decide)).trans (by decide +kernel)

/-- Run the two instructions of a linked trampoline. -/
local macro "tree_hop " code:ident : tactic =>
  `(tactic|
    (intro m r same
     have text := fun i hi => (same _ (($code).2.1.2 i hi)).trans (($code).2.2 i hi)
     have ex := ($code).1
     dsimp only at text ex
     change Text.Mapped _ _ m at text
     rv_block text
     exact ⟨_, .refl, by dsimp only; decide, fun k ne => by simp [put_apply, ne], rfl⟩))

/-- The trampoline to the comparison of bytes. -/
theorem hopCompare
    (code : Linked p I start (btcdRV64BytesCompareTrampolineBase, btcdRV64BytesCompareTrampoline)) :
    Hops p I start btcdRV64BytesCompareTrampolineBase btcdRV64BytesCompareBase := by
  tree_hop code

/-- The trampoline to the allocator of slices. -/
theorem hopSlice
    (code : Linked p I start (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline)) :
    Hops p I start btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceBase := by
  tree_hop code

/-- The trampoline to the byte move. -/
theorem hopMove
    (code : Linked p I start (btcdRV64MemmoveTrampolineBase, btcdRV64MemmoveTrampoline)) :
    Hops p I start btcdRV64MemmoveTrampolineBase btcdRV64MemmoveBase := by
  tree_hop code

/-- The trampoline to the test of equal bytes. -/
theorem hopEqual
    (code : Linked p I start (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)) :
    Hops p I start btcdRV64MemEqualTrampolineBase btcdRV64MemEqualBase := by
  tree_hop code

/-- The trampoline to the comparison of two errors. -/
theorem hopErrors
    (code : Linked p I start
      (btcdRV64InterfaceEqualTrampolineBase, btcdRV64InterfaceEqualTrampoline)) :
    Hops p I start btcdRV64InterfaceEqualTrampolineBase btcdRV64InterfaceEqualBase := by
  tree_hop code

/-- A trampoline keeps the frame, the memory and the argument registers. -/
theorem ReadyIn.hop {sp a b : Word} {depth top cost : Nat} {area : List (Nat × Nat)}
    {first : Memory} {l : Fields} {s : State} {post : State → Prop}
    (h : ReadyIn top area p H sp g depth I start first a l cost s) (jump : Hops p I start a b)
    (next : ∀ t, ReadyIn top area p H sp g depth I start first b l cost t →
      (∀ k, k ≠ 31 → t.regs k = s.regs k) → t.mem = s.mem → Served p lib post t) :
    Served p lib post s := by
  refine .block (from_pc h.pc (jump s.mem s.regs h.locals.frame.same)) fun t ⟨pc, regs, mem⟩ =>
    next t (h.goto ⟨pc, ?_, ?_⟩ mem) regs mem
  · exact (regs 2 (by decide)).trans h.stack
  exact (regs 27 (by decide)).trans h.thread

end BtcLean.Impl.ISA.RV64.Taproot
