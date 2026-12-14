import BtcLean.Impl.ISA.RV64.ExecutePushFirst
import BtcLean.Impl.ISA.RV64.EngineParseComplete

/-!
  # First payload from the linked RV64 constructor entry

  The constructor parses both scripts and leaves the P2SH marker
  unset. With minimal-data and witness checks disabled, Execute
  begins with scriptSig, or scriptPubKey when scriptSig is empty.

  Checked claims:
  * The four typed allocations of NewEngine suffice to reach the
    first checked data push and both returns to Step.
  * The selected script supplies the payload and the suffix after
    the consumed token parses completely.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine

variable {old : Word} {live : Word → Prop} {respond : State → Option State}
  {sig pk : List UInt8} {i total : Nat}

/-- A bounded initial data push on the selected script reaches Step
after executeOpcode, with the original payload in the first main
stack slot. This stops before Step checks the combined stack depth. -/
theorem newEngineFirstPush (env : Setup p live old m)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i total sig.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (skip : ((r 15).truncate 32).zeroExtend 64 &&& 1 = 0 ∨ Script.isPayToScriptHash pk = false)
    (stack : r 2 = old + 200)
    (runtime : Objects p live respond old r m)
    (apart : ∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (free : StackClear live old)
    (image : ParserImage p live m old (r 27))
    (first : ParseInput p live m old (r 27) e.script e.cap sig)
    (second : ParseInput p live m old (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (support : StackSetup p live old m) (allocations : StackAllocations p live respond old r m)
    (minimal : ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0)
    (witness : ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0)
    (src : Transaction p live old (r 13)) (even : r 1 &&& ~~~1 = r 1)
    (images : Images p live old m)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (table : Span p.readable btcdRV64OpcodesBase (256 * 32))
    (outside : ∀ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script (word sig.length) e.cap s →
      DispatchStack p live old vm main ∧ DisjointRead (dispatchBase old) 472 main (24 * 1003))
    (ra : Word) (selected : bytes = if sig = [] then pk else sig)
    (nonempty : 0 < bytes.length)
    (parsed : Script.Token.read bytes[0] (bytes.drop 1) = some (token, rest))
    (lo : 1 ≤ token.opcode.toNat) (hi : token.opcode.toNat ≤ 78)
    (bounded : token.data.length ≤ 520) :
    let data := if sig = [] then r 10 else e.script
    let capacity := if sig = [] then r 12 else e.cap
    Spend.Parses rest ∧ ∃ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script (word sig.length) e.cap s ∧
      CheckedArrives p (invoke s ra)
        (FirstPush p live m old vm main ra (r 27) data bytes capacity.toNat token rest s) := by
  have nil : word sig.length = 0 ↔ sig = [] := by
    constructor
    · intro h
      have len := congrArg BitVec.toNat h
      simp [word] at len
      exact List.length_eq_zero_iff.mp (by omega)
    rintro rfl
    rfl
  have active : word sig.length ≠ 0 ∨ r 11 ≠ 0 := by
    by_cases empty : sig = []
    · right
      intro h
      have len := congrArg BitVec.toNat (size.symm.trans h)
      simp [word] at len
      rw [selected, ite_eq_left empty] at nonempty
      omega
    exact .inl (mt nil.mp empty)
  have room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat := by
    have low := first.access.layout.read.1
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top old)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child old).toNat + 224) % 2 ^ 64 = old.toNat at eq
    change _ < (old.toNat + 128) % 2 ^ 64
    omega
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_unlessHash env e active clean push skip stack first.access.guard room runtime apart
      free image first second size sigOk pkOk support allocations minimal witness src even
  obtain ⟨frame, array⟩ := outside vm pair main alt s ret
  let data := if sig = [] then r 10 else e.script
  let capacity := if sig = [] then r 12 else e.cap
  have ctx : ParseInput p live m old (r 27) data capacity bytes := by
    rw [selected]
    unfold data capacity
    split
    · exact second
    exact first
  have length : (if word sig.length = 0 then r 11 else word sig.length) = word bytes.length := by
    simp only [selected, size, nil]
    split <;> rfl
  have bound : bytes.length ≤ 10000 := by rw [selected]; split <;> assumption
  obtain ⟨tail, run⟩ :=
    firstPush ret env images image ctx code dispatch table stack free apart frame array
      (by simp only [nil, data]) length (by simp only [nil, capacity]) nonempty bound
      parsed lo hi bounded ra
  exact ⟨tail, vm, pair, main, alt, s, ret, run⟩

end BtcLean.Impl.ISA.RV64.Execute
