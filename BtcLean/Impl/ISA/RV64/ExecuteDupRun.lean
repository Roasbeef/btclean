import BtcLean.Impl.ISA.RV64.ExecuteDupResult
import BtcLean.Impl.ISA.RV64.ExecuteSplitRun

/-!
  # A scriptSig push followed by OP_DUP on RV64

  The first Step installs the payload. The locking Step starts
  from the checked switch with that same slot and a fresh counter.

  Checked claims:
  * The locking Step reads OP_DUP, duplicates the unlocking slice
    and charges one operation.
  * Execute reaches the linked caller with the original payload's
    Boolean value and one remaining item.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


/-- After a successful constructor, Execute runs one unlocking push
and a locking OP_DUP through both Step returns and the final test. -/
theorem executeDup
    (ret : Returned p live respond old vm pair main alt r m script (word bytes.length) sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) script sigCap bytes)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) [118])
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (helper : Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess p btcdRV64DupNBase btcdRV64DupN.size))
    (extra : ∀ a k, Span live a k → DisjointRead old 296 a k →
      DisjointRead (dupBase (dispatchBase old)) 156 a k)
    (space : (readLE m (r 27 + 16) 8).toNat < (dupBase (dispatchBase old) + 128).toNat)
    (deep : DupFrame p (dispatchBase old) vm main 1003)
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (stack : r 2 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (frame : DispatchStack p live old vm main)
    (array : DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (link : ra &&& ~~~1 = ra) (length : r 11 = 1)
    (unlock : Spend.PushSequence bytes [token]) (sigSmall : bytes.length ≤ 10000)
    (calls : SplitPushCalls p live respond m old vm pair main ra (r 27) (invoke s ra)) :
    SplitPushReturn p live respond m old vm ra (r 27) (invoke s ra)
      (Script.castToBool token.data) := by
  obtain ⟨during, regions, headers, runtime, later⟩ := calls
  obtain ⟨valid, parsed, ⟨lo, hi⟩, pos, bound⟩ := unlock.singleRead
  have nz : word bytes.length ≠ 0 := by
    intro eq
    have eq' := congrArg BitVec.toNat eq
    simp [word] at eq'
    omega
  have nonzero : r 11 ≠ 0 := by rw [length]; decide
  obtain ⟨_, t, _, req⟩ :=
    firstPush ret env images image first code dispatch table stack free apart frame array
      (ite_eq_right nz) (ite_eq_right nz) (ite_eq_right nz) valid sigSmall parsed lo hi bound ra
  obtain ⟨clear, clearPair⟩ := objectsClear ret apart
  obtain ⟨_, _, _, _, h⟩ := ret
  obtain ⟨u, via, ready, item, control, _⟩ :=
    req.switch h env images image first second clear free clearPair away frame array drop
      regions headers runtime clean valid sigSmall parsed length nonzero
  have depth : readLE u.mem (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc, word] using ready.header.2.1
  have replies := later u via ready.pc ready.fields.1 depth
  have read : Script.Token.read 118 [] = some (⟨118, []⟩, []) := rfl
  obtain ⟨v, path, post, original, copy, _, kept⟩ :=
    ready.dup item (.inr rfl) (.of h) env images image second code dispatch helper table clear free
      frame array deep extra space (by decide) (by decide) (by decide) (by decide) read rfl
  have both := post.splitStackAt original copy (control.trans kept) h clean
  exact ⟨during, u, via, ready.pc, ready.fields.1, depth,
    both.returnsDup post path h env images image second clear free frame array drop checks link
      replies pos⟩

end BtcLean.Impl.ISA.RV64.Execute
