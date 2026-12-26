import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.TagImages
import BtcLean.Impl.ISA.TagMap
import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The runtime lookup of a tag on x86-64

  TaggedHash calls runtime.mapaccess2_faststr to look its tag up in a map. The
  code of the lookup stays outside the proof. This module states what a call
  needs and what it returns.

  Checked claims:
  * The contract names the registers and the result of the call.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every lookup of a string in a table of tag hashes. The
result is the address of 32 bytes that nobody changes: the value for the key,
or zeros if the key is not there. The low byte of RBX tells the two cases
apart. The premise holds for the table, so a value is the digest of its key. -/
def Looks (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (key : List UInt8) (s : State),
    GoEnter p H depth 40 btcdAMD64MapAccess2FastStrBase btcdAMD64MapAccess2FastStr I start s →
    s.regs 0 = btcdAMD64TagMapTypeBase →
    Mapped btcdAMD64TagMapTypeBase btcdAMD64TagMapType s.mem → TagMap p I start (s.regs 3) →
    Span (fun x => p.readable x ∧ I x) btcdAMD64ZeroValue 32 →
    s.regs 7 = word key.length → key.length < 2 ^ 32 →
    Source p H ⟨s.regs 4, depth, 40⟩ s.mem (s.regs 1) key.length →
    ShaReply.argument s.mem (s.regs 1) (word key.length) = key →
    Answers lib s fun t => Back s t ∧ Span (fun x => p.readable x ∧ I x) (t.regs 0) 32 ∧
      ((t.regs 3).truncate 8 ≠ 0#8 → ShaReply.argument start (t.regs 0) 32 = Sha256.sha256 key) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] 0 s.mem t.mem

end BtcLean.Impl.ISA.X86
