import BtcLean.Impl.ISA.X86.ExecuteDupStep
import BtcLean.Impl.ISA.X86.ExecuteSplitDrop

/-!
  # The terminal x86-64 Step check after OP_DUP

  Checked claims:
  * The cursor has reached the end of the one-byte locking program.
  * The two-item stack passes the actual depth check and Step
    calls DropN with opcode index one.
-/


namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {respond : State → Option State} {limit : Word} {first : Script.Token}

/-- After a single locking OP_DUP, the depth check and exhausted
tokenizer take Step to DropN with the incremented opcode index. -/
theorem DupAfter.drop
    (post : DupAfter live m old fs vm main bp ra g data 1 [118] 0 cap 0 0 0 ptr len limit t u w)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old g data capacity [118]) :
    CheckedArrives p w (DropAt w.mem (child old) fs vm g 1) := by
  obtain ⟨addr, top, base, thread, seg, lo, hi, nil, _, _, head, _⟩ := post.back
  obtain ⟨_, _, _, empty, _, cond, _⟩ := post.context
  have cursor : readLE w.mem (vm + 204) 4 = 1 := by
    have pos := congrArg (BitVec.ofInt 32) post.next.view.cursor
    rw [BitVec.add_assoc, signed32, BitVec.ofInt_toInt] at pos
    change (readLE w.mem (vm + 204) 4).truncate 32 = 1 at pos
    rw [← Next.readFour, pos]
    rfl
  apply terminalDepth (d := 1) ⟨addr, top, base, thread, seg, lo, hi, nil⟩
    post.saved.2.2.2.2.2.2.2 post.position _ cursor _ _ post.kept engine env images ctx
    (by decide) cond empty
  · simpa [BitVec.add_assoc, word] using post.next.clear
  · simpa [BitVec.add_assoc, word] using post.next.view.size
  simpa [BitVec.add_assoc] using head.2.1

end BtcLean.Impl.ISA.X86.Execute
