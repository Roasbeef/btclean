import BtcLean.Impl.ISA.X86.AbstractLoop
import BtcLean.Impl.ISA.X86.AltLoop
import BtcLean.Impl.ISA.X86.EqualLoop
import BtcLean.Impl.ISA.X86.IfDupRun
import BtcLean.Impl.ISA.X86.LoopContracts
import BtcLean.Impl.ISA.X86.LoopObligations
import BtcLean.Impl.ISA.X86.LoopPrices
import BtcLean.Impl.ISA.X86.OpIf
import BtcLean.Impl.ISA.X86.PickRun
import BtcLean.Impl.ISA.X86.RollIndexRun
import BtcLean.Impl.ISA.X86.SizeRun
import BtcLean.Impl.ISA.X86.StackLoop

/-!
  # The stack opcodes and the conditionals in the x86-64 script loop

  Checked claims:
  * With the image, the library and enough stack and heap, OP_IF, OP_NOTIF, the
    altstack opcodes, OP_IFDUP, OP_PICK, OP_ROLL, OP_SIZE, OP_EQUAL and
    OP_EQUALVERIFY do what the Script rule says.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

variable {j : Job} {lib : Library} {f : Fees}

/-- The opcodes for the stack and the conditionals. -/
def shuffleSites : List (Nat × Word) :=
  [(99, 0x78f620), (100, 0x78f740), (107, 0x78ffc0), (108, 0x790120), (115, 0x790280),
    (121, 0x790480), (122, 0x7906a0), (130, 0x790760), (135, 0x790860), (136, 0x790a20)]

/-- Every one of these opcodes does what the Script rule says. -/
theorem shuffles_plug (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (r : Runtime j.p lib j.H f) (P : Prices j f) (op : UInt8) (fn : Word)
    (site : (op.toNat, fn) ∈ shuffleSites) : Handles j lib fn opcodeArgs op := by
  have text {t : Word × Array (BitVec 8)} (mem : t ∈ loopTexts) (v : Visit) (m : Memory)
      (h : j.extra v.I m) := (image _ _ h).text mem
  have small := P.small 0 (by decide)
  have deep := P.deep
  have stack (v : Visit) (m : Memory) (h : j.extra v.I m) := (image _ _ h).stack r
  have pop (v : Visit) (m : Memory) (h : j.extra v.I m) := (image _ _ h).pop r
  have equal (v : Visit) (m : Memory) (h : j.extra v.I m) := (image _ _ h).equal r
  have nine := P.small 9 (by decide)
  simp only [shuffleSites, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
  rcases site with ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ |
    ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ | ⟨name, rfl⟩ <;>
    obtain rfl := byte_name name
  · exact OpIf.opcodeIf_runs (fun I m h => (image I m h).opens r (by simp [loopTexts]))
      (by omega) (by have := P.small 24 (by decide); omega) P.words
  · exact OpIf.opcodeNotIf_runs (fun I m h => (image I m h).opens r (by simp [loopTexts]))
      (by omega) (by have := P.small 24 (by decide); omega) P.words
  · exact toAlt_runs (by omega) (by omega) (text (by simp [loopTexts])) stack
  · exact fromAlt_runs (by omega) (by omega) (text (by simp [loopTexts])) stack
  · exact if_dup_runs (by omega) (by omega) (text (by simp [loopTexts])) stack
  · exact pick_runs (by omega) (by omega) (text (by simp [loopTexts])) pop
  · exact roll_runs (by omega) (by omega) (fun v m h =>
      ⟨text (by simp [loopTexts]) v m h, text (by simp [loopTexts]) v m h⟩) pop
  · exact size_runs (by omega) (by omega) (text (by simp [loopTexts]))
      fun v m h => ⟨stack v m h, (image _ _ h).push r⟩
  · exact equal_runs (by omega) (by omega) equal
  · refine equal_verify_runs (by omega) (text (by simp [loopTexts])) equal
      (fun v m h => (image _ _ h).verify r) (fun v m h => (image _ _ h).named _) fun v m h => ?_
    have short := (image _ _ h).short 136
    have := P.small _ (show (BtcLean.Impl.Btcd.RiscV.readLE m
      (Tokenizer.record btcdAMD64OpcodesBase 136 + 16) 8).toNat + 7 ≤ 128 by omega)
    omega

/-- The methods of the stack, with OP_NIP and OP_TUCK. -/
theorem methods_plug (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (r : Runtime j.p lib j.H f) (P : Prices j f) :
    (∀ (op : UInt8) (n off : Nat) (fn : Word),
      (op.toNat, n, off, fn) ∈ stackSites → Handles j lib fn (stackArgs n) op) ∧
    Leaves j lib btcdAMD64NipNBase (stackArgs 1) 119 (· 7) ∧
    Handles j lib btcdAMD64TuckBase tuckArgs 125 := by
  have small := P.small 0 (by decide)
  have deep := P.deep
  have code (v : Visit) (m : Memory) (h : j.extra v.I m) := (image _ _ h).methods r
  exact ⟨methods_run code (by omega) (by omega), nip_runs code (by omega) (by omega),
    tuck_runs code (by omega) (by omega)⟩

/-- OP_VERIFY. -/
theorem verify_plug (image : ∀ I m, j.extra I m → LoopImage j.p I m)
    (r : Runtime j.p lib j.H f) (P : Prices j f) :
    Handles j lib btcdAMD64AbstractVerifyBase (verifyArgs 20) 105 := by
  have deep := P.deep
  refine verify_runs (fun v m h => (image _ _ h).verify r) (fun v m h => (image _ _ h).named _)
    (by omega) fun v m h => ?_
  have short := (image _ _ h).short 105
  have := P.small _ (show (BtcLean.Impl.Btcd.RiscV.readLE m
    (Tokenizer.record btcdAMD64OpcodesBase 105 + 16) 8).toNat + 7 ≤ 128 by omega)
  omega

end BtcLean.Impl.ISA.X86.Loop
