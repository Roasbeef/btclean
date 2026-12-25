import BtcLean.Impl.ISA.X86.ExecutePushNext
import BtcLean.Impl.ISA.X86.ExecutePushIteration

/-!
  # Two checked x86-64 data pushes from Execute

  The second opcode is read at the first token's encoded byte size.
  The main stack holds two consecutive Go slice headers, each backed
  by the same selected script.

  Checked claims:
  * A checked first push and a second legal data push reach Step's
    second dispatch return. Both exact slices and all payload bytes
    survive, and the remaining suffix still parses.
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

variable {op : UInt8} {tail : List UInt8} {next : Script.Token}

/-- The second push on the selected script leaves two items
at slots zero and one. The cursor skips both encodings, the
opcode index is one and no operation has been charged. -/
theorem FirstPush.secondPush
    (first : FirstPush p live m old fs vm main (r 5) ra (r 14) data bytes capacity.toNat
      token (op :: tail) s u)
    (h : Success p live old fs vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) data capacity bytes)
    (code : DispatchImages p live old m)
    (free : StackClear live old) (clear : Clear old vm 440)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (bound : bytes.length ≤ 10000)
    (read : Script.Token.read op tail = some (next, rest))
    (push : 1 ≤ next.opcode.toNat ∧ next.opcode.toNat ≤ 78)
    (limit : next.data.length ≤ 520) :
    bytes.drop (token.byteSize + next.byteSize) = rest ∧ Spend.Parses rest ∧
    CheckedArrives p (invoke s ra) (fun w =>
      ∃ start call, CheckedTrace p (invoke s ra) start ∧
        PushReady live m old fs vm main (r 5) ra (r 14) data (if len = 0 then 1 else 0)
          bytes token.byteSize capacity.toNat 1 1 0 start ∧
        ReadOpcode p start (child old) vm data bytes token.byteSize capacity.toNat
          next rest 1 0 call ∧ CheckedTrace p call w ∧
        PushAfter p live m old vm main (r 5) ra data bytes token.byteSize capacity.toNat
          1 next 1 0 start call w ∧
        PushItem p w.mem main data bytes.length 0 capacity.toNat 0 token) := by
  obtain ⟨suffix, pc, start, trace, ready, item⟩ :=
    first.nextStep h env images image ctx code free clear outside bound (by simp)
  rw [List.drop_eq_getElem_cons ready.remaining.1] at suffix
  obtain ⟨rfl, rfl⟩ := List.cons.inj suffix
  obtain ⟨endPos, valid, call, path, _, w, run, _, last, after⟩ :=
    ready.push (.of h) env images image ctx code free clear outside (by decide) bound read push
      limit
  exact ⟨endPos, valid, pc, w, (trace.trans path.trace).trans (run.tail last),
    start, call, trace, ready, path, run.tail last, after,
    item.keep ctx ready.kept after.kept after.done.previous⟩

end BtcLean.Impl.ISA.X86.Execute
