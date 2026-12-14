import BtcLean.Impl.ISA.X86.ExecuteDupStep
import BtcLean.Impl.ISA.X86.ExecutePushReady

/-!
  # The x86-64 Step following OP_DUP

  Checked claims:
  * The checked stack test, return and next Step call preserve
    every header including the copy and retain the opcode charge.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- Reentering Step after DUP has exactly the two writes of
the loop, to the ordinal and the return address. -/
theorem DupAfter.againWithMemory {ptr limit : Word} {n : Nat}
    (done : DupAfter live m old fs vm main bp ra g data index bytes pos cap d n ordinal
      ptr len limit t u w)
    (access : StepAccess p (child old) vm g data bytes)
    (space : PushSpace p (child old) vm main data bytes.length (d + 1) 1003)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (images : Images p live old m)
    (depth : d + 2 ≤ 1000) (bound : bytes.length ≤ 10000)
    (more : pos + 1 < bytes.length) (valid : Spend.Parses (bytes.drop (pos + 1))) :
    CheckedArrives p w (fun v =>
      PushReady live m old fs vm main bp ra g data index bytes (pos + 1) cap (d + 2)
        (ordinal + 1) (word (n + 1)) v ∧
      PushControl vm t.mem v.mem ∧ v.mem = repeatCall w.mem (child old) vm ordinal ∧
      ∀ off k : Nat, off + k ≤ 24 * (d + 2) →
        readLE v.mem (main + word off) k = readLE w.mem (main + word off) k) := by
  obtain ⟨addr, top, _, thread, seg, lo, hi, nil, _, _, header, _⟩ := done.back
  have total : readLE w.mem (vm + 296) 8 = word (d + 2) := by
    simpa [BitVec.add_assoc] using header.2.1
  obtain ⟨pc, v, trace, entry⟩ := repeatAfter addr top thread seg lo hi nil done.next
    done.position total access space.write done.saved (images.method.after done.kept).1
    (images.loop.after done.kept).1 images.loop.2.1 done.context.2.2.2.1 depth more bound
  obtain ⟨control, ready⟩ := entry.restore done.next header done.current done.charged access
    space engine free done.saved done.err done.kept done.context more valid
  refine ⟨pc, v, trace, ready, done.control.trans control, entry.2.2.2.2.2.2.2.2, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, mem⟩ := entry
  intro off k fits
  rw [mem, repeatCall]
  exact (((space.frame.flip.field off k (by omega)).storeField 376 8 (by decide)).read_store
    _ _).trans (((space.away.flip.field off k (by omega)).storeField 160 8
      (by decide)).read_store _ _)

/-- After OP_DUP a nonempty suffix makes Step return to Execute
and reenter with the same headers and the next opcode index. -/
theorem DupAfter.again {ptr limit : Word} {n : Nat}
    (done : DupAfter live m old fs vm main bp ra g data index bytes pos cap d n ordinal
      ptr len limit t u w)
    (access : StepAccess p (child old) vm g data bytes)
    (space : PushSpace p (child old) vm main data bytes.length (d + 1) 1003)
    (engine : Allocated p live old vm 440) (free : StackClear live old)
    (images : Images p live old m)
    (depth : d + 2 ≤ 1000) (bound : bytes.length ≤ 10000)
    (more : pos + 1 < bytes.length) (valid : Spend.Parses (bytes.drop (pos + 1))) :
    CheckedArrives p w (fun v =>
      PushReady live m old fs vm main bp ra g data index bytes (pos + 1) cap (d + 2)
        (ordinal + 1) (word (n + 1)) v ∧
      PushControl vm t.mem v.mem ∧
      ∀ off k : Nat, off + k ≤ 24 * (d + 2) →
        readLE v.mem (main + word off) k = readLE w.mem (main + word off) k) := by
  obtain ⟨pc, v, trace, ready, control, _, slots⟩ :=
    done.againWithMemory access space engine free images depth bound more valid
  exact ⟨pc, v, trace, ready, control, slots⟩

end BtcLean.Impl.ISA.X86.Execute
