import BtcLean.Impl.ISA.Spend.SplitPush
import BtcLean.Impl.ISA.RV64.ExecuteSplitStack

/-!
  # The first locking opcode writes the second slot

  The main stack depth is one, while the byte cursor, opcode
  ordinal and charge all start at zero.

  Checked claims:
  * A single nonempty push consumes every byte in its own script.
  * The linked first locking push appends exactly its own payload.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest pk : List UInt8} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

/-- The locking Step pushes its single token above the existing
unlocking payload, with no charge and a cursor at the locking end. -/
theorem PushReady.splitPush
    (ready : PushReady live m old vm main ra (r 27) (r 10) 1 pk 0 (r 12).toNat 1 0 0 step)
    (first : PushItem p live m old main script 0 0 sigCap.toNat token step.mem)
    (control : PushControl vm s.mem step.mem)
    (h : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (size : pk.length ≤ 10000) (lock : Spend.PushSequence pk [next]) :
    CheckedArrives p step (fun t =>
      PushAfter live m old vm main ra (r 27) (r 10) 1 pk pk.length (r 12).toNat 2 0 0 t ∧
      SplitStack p live m old vm main ra script sigCap (r 10) (r 12) 1 token next t.mem) := by
  obtain ⟨inside, parsed, ⟨lo, hi⟩, _, bound⟩ := lock.singleRead
  obtain ⟨_, _, t, path, post, item, prior, kept⟩ :=
    ready.pushControl (.inr rfl) (.of h) env images image ctx code dispatch table clear free
      frame array (by decide) size inside (by simpa using lock.parses) parsed lo hi bound
  have full : 0 + next.byteSize = pk.length := by
    have consumed := (Script.Token.read_consumes parsed).2.2.2
    simp only [List.length_cons, List.length_drop, List.length_nil] at consumed
    omega
  rw [full] at post
  exact ⟨t, path, post, post.splitStack first item prior (control.trans kept) h clean⟩

end BtcLean.Impl.ISA.RV64.Execute
