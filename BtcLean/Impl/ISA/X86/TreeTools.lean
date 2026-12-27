import BtcLean.Impl.ISA.X86.ErrorCalls
import BtcLean.Impl.ISA.X86.GoCompares
import BtcLean.Impl.ISA.X86.GoCopies
import BtcLean.Impl.ISA.X86.InterfaceEqual
import BtcLean.Impl.ISA.X86.SchnorrCalls
import BtcLean.Impl.ISA.X86.TaprootHash
import BtcLean.Impl.ISA.X86.TaprootTools
import BtcLean.Impl.ISA.X86.TreeCalls

/-!
  # The inputs of btcd's Taproot commitment check on x86-64

  The proofs of the commitment check need its code, its constants, the
  library contracts and the parts of the signature hash that it shares: the
  allocator and the buffer. This module collects them. It also reads the
  variables of the three tags.

  Checked claims:
  * The parts stay valid for a callee that treats more memory as input.
  * The variable of a tag holds the address and the length of its text.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code that the control block parser and the commitment check run or
enter. -/
def treeTexts : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64ParseControlBlockFieldsBase, btcdAMD64ParseControlBlockFields),
    (btcdAMD64VerifyTaprootLeafCommitmentBase, btcdAMD64VerifyTaprootLeafCommitment),
    (btcdAMD64TapscriptRootHashBase, btcdAMD64TapscriptRootHash),
    (btcdAMD64TapLeafHashBase, btcdAMD64TapLeafHash),
    (btcdAMD64TapBranchHashBase, btcdAMD64TapBranchHash),
    (btcdAMD64TapTweakHashBase, btcdAMD64TapTweakHash),
    (btcdAMD64TaprootOutputKeyBase, btcdAMD64TaprootOutputKey),
    (btcdAMD64TaprootOutputKeyFromTweakBase, btcdAMD64TaprootOutputKeyFromTweak),
    (btcdAMD64SchnorrParsePubKeyBase, btcdAMD64SchnorrParsePubKey),
    (btcdAMD64WriteVarBytesBase, btcdAMD64WriteVarBytes),
    (btcdAMD64BytesCompareBase, btcdAMD64BytesCompare),
    (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice),
    (btcdAMD64MemmoveBase, btcdAMD64Memmove),
    (btcdAMD64MemEqualBase, btcdAMD64MemEqual),
    (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody),
    (btcdAMD64InterfaceEqualBase, btcdAMD64InterfaceEqual),
    (btcdAMD64ConvTBase, btcdAMD64ConvT)]

/-- The constants that the commitment check or its callees read. -/
def treeConstants : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64ByteTypeBase, btcdAMD64ByteType), (btcdAMD64ErrTweakRangeBase, btcdAMD64ErrTweakRange),
    (btcdAMD64ErrTweakInfinityBase, btcdAMD64ErrTweakInfinity),
    (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType),
    (btcdAMD64ErrorStringITabBase, btcdAMD64ErrorStringITab),
    (btcdAMD64ErrorStringPointerTypeBase, btcdAMD64ErrorStringPointerType)]

/-- The code, the constants and the services. -/
structure TreeTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) : Prop where
  /-- The parts that the signature hash uses as well. -/
  base : Tools p lib H (8 + e) I start e fee most
  /-- The code. -/
  texts : ∀ t ∈ treeTexts, Linked p I start t
  /-- The constants. -/
  constants : ∀ t ∈ treeConstants, Constant p I start t
  /-- The tags. -/
  tags : ∀ k : TapTag, Constant p I start k.x86.1 ∧ Constant p I start k.x86.2
  /-- The slice of two hashes, their comparison and the key tweak. -/
  calls : TreeCalls p lib H e most fee
  /-- The byte move. -/
  copies : Copies p lib H
  /-- The comparison of bytes. -/
  compares : Compares p lib H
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
    constants := fun t mem => (h.constants t mem).widenX86 f
    tags := fun k => ⟨(h.tags k).1.widenX86 f, (h.tags k).2.widenX86 f⟩ }

/-- The parts stay valid while the inputs do. -/
theorem TreeTools.now (h : TreeTools p lib H I start e fee most) (f : GoFrame p H A g I start m) :
    TreeTools p lib H I m e fee most := by
  have := h.widen (J := fun _ => False) f
  rwa [show (fun x => I x ∨ False) = I from funext fun x => or_false _] at this

/-- The three words of a tag variable: the text, its length and its capacity. -/
theorem tag_words (user : Canonical p) (k : TapTag) (tag : Constant p I start k.x86.1)
    (f : GoFrame p H A g I start m) :
    (UserSpan p.readable k.x86.1.1 8 ∧ UserSpan p.readable (k.x86.1.1 + 8) 8 ∧
      UserSpan p.readable (k.x86.1.1 + 16) 8) ∧ readLE m k.x86.1.1 8 = k.x86.2.1 ∧
      readLE m (k.x86.1.1 + 8) 8 = word k.size ∧ readLE m (k.x86.1.1 + 16) 8 = word k.size := by
  have loaded := tag.now f
  have read := tag.1
  cases k <;> dsimp only [TapTag.x86, TapTag.size] at loaded read ⊢ <;>
  · refine ⟨⟨user.read (by simpa using read.field 0 8 (by decide)),
      user.read (read.field 8 8 (by decide)), user.read (read.field 16 8 (by decide))⟩, ?_, ?_, ?_⟩
    · simpa using (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) loaded 0 8 (by decide)).trans
        (by decide +kernel)
    · exact (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) loaded 8 8 (by decide)).trans
        (by decide +kernel)
    · exact (BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) loaded 16 8 (by decide)).trans
        (by decide +kernel)

end BtcLean.Impl.ISA.X86.Taproot
