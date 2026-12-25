import BtcLean.Impl.ISA.RV64.ExecutePushAgain

/-!
  # Two RV64 data pushes from the public Execute entry

  The first read leaves a nonempty suffix. Step returns false
  with a nil error and the loop calls it again. The second push
  can be direct or prefixed and need not end the script.

  Checked claims:
  * The second push starts at the first token's full byte size.
  * Both items retain their exact headers and payload bytes.
  * The main stack has depth two, Step's opcode index is one
    and the charged count is zero before the next stack check.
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
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {op : UInt8} {tail : List UInt8}

/-- Reading the head of a suffix gives the independent read at the
original script's corresponding byte position. -/
theorem readSuffix (suffix : bytes.drop pos = op :: tail)
    (parsed : Script.Token.read op tail = some (token, rest)) :
    ∃ inside : pos < bytes.length,
      Script.Token.read bytes[pos] (bytes.drop (pos + 1)) = some (token, rest) := by
  have inside : pos < bytes.length := by
    have len := congrArg List.length suffix
    rw [List.length_drop, List.length_cons] at len
    omega
  rw [List.drop_eq_getElem_cons inside] at suffix
  obtain ⟨rfl, rfl⟩ := List.cons.inj suffix
  exact ⟨inside, parsed⟩

/-- From the first checked push of either selected script, the
next complete bounded push returns to Step with both items intact
and the cursor at the start of the remaining parseable suffix. -/
theorem FirstPush.secondPush
    (req : FirstPush p live m old vm main ra (r 27) data bytes capacity.toNat token
      (op :: tail) s t)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (ctx : ParseInput p live m old (r 27) data capacity bytes)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (clear : Clear old vm 440) (free : StackClear live old)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (nonempty : 0 < bytes.length) (size : bytes.length ≤ 10000)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, op :: tail))
    (second : Script.Token.read op tail = some (next, rest))
    (lo : 1 ≤ next.opcode.toNat) (hi : next.opcode.toNat ≤ 78)
    (bounded : next.data.length ≤ 520) :
    rest = bytes.drop (token.byteSize + next.byteSize) ∧ Spend.Parses rest ∧
    CheckedArrives p (invoke s ra) (fun w =>
      PushAfter live m old vm main ra (r 27) data (if len = 0 then 1 else 0) bytes
        (token.byteSize + next.byteSize) capacity.toNat 2 1 0 w ∧
      PushItem p live m old main data 0 0 capacity.toNat token w.mem ∧
      PushItem p live m old main data 1 token.byteSize capacity.toNat next w.mem) := by
  obtain ⟨suffix, whole, _, u, first, ready, item⟩ :=
    req.nextStep success env images image ctx clear free frame array nonempty size parsed
      (by simp)
  obtain ⟨inside, read⟩ := readSuffix suffix.symm second
  rw [suffix] at whole
  obtain ⟨remaining, valid, w, run, after, pushed, prev⟩ :=
    ready.push (.first (by split <;> simp)) (.of success) env images image ctx code dispatch table
    clear free
      frame array (by decide) size inside whole read lo hi bounded
  exact ⟨remaining, valid, w, first.trans run, after, item.keep prev (by decide) after.kept, pushed⟩

end BtcLean.Impl.ISA.RV64.Execute
