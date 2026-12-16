import BtcLean.Impl.ISA.X86.VerifyUnlockShaFrame

/-!
  # The x86-64 P2PKH caller at SHA-256 construction

  The two decoded pushes determine the bytes in the three live
  slots. The handler selects the third slot and clears the 104-byte
  context before calling the linked SHA-256 constructor. This path
  ends at its first instruction.

  Checked claims:
  * The constructor receives thirteen zero words and a checked link.
  * The selected key, result allocation and remaining script survive.
  * The entry needs only the two encoded pushes and the locking program.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.RV64 (Span)

variable {array fresh : Word} {t u call out last ctor : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The constructor receives the zeroed workspace while the
handler retains the copied key, digest allocation and cursor. -/
structure ShaCall (sig hash signature key : List UInt8) (array ptr address fresh : Word)
    (last ctor : State) : Prop where
  /-- The verifier has actually executed both interpreters up to the clear. -/
  prior : ∃ old v t u call out,
    ShaPrefix sig hash signature key old ptr address v array fresh t u call out last
  /-- The interpreter clears the context and calls the constructor. -/
  path : Eval.Hash.Constructor permissions 0 sp last ctor
  /-- Both hash objects retain their linked methods. -/
  text : HashText ctor.mem
  /-- The calling interpreter is still present. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript ctor.mem
  /-- The thread register still addresses the guard. -/
  tls : ctor.fsBase = 0x6000
  /-- R13 selects the copied key slot. -/
  top : ctor.regs 13 = array + 48
  /-- The constructor can read its whole workspace. -/
  read : UserSpan permissions.readable (sp + 1488#64) 104
  /-- The constructor can write its whole workspace. -/
  write : UserSpan permissions.writable (sp + 1488#64) 104
  /-- REP STOSQ cleared all thirteen words. -/
  zero : ∀ i : Nat, i < 13 → readLE ctor.mem (sp + 1488#64 + word (8 * i)) 8 = 0
  /-- The verifier retains the occupied stack and spare capacity. -/
  stack : MainStack permissions live ctor.mem sp array 4
    [(ptr, signature), (address, key), (fresh, key)]
  /-- The copied key is readable and separate from the digest and caller. -/
  source : ShaInput permissions sp (reader 20) fresh key ctor
  /-- The vector describes the twenty-byte result allocation. -/
  result : Core.Output.Header ctor.mem (sp + 960#64) (reader 20) (reader 20 + 20)
    (reader 20 + 20)
  /-- The new result contains only zeros. -/
  bytes : ∀ i : Nat, i < 20 → ctor.mem (reader 20 + word i) = 0
  /-- The next opcode pushes the committed twenty bytes. -/
  rest : Core.ScriptRange ctor.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The responder still tracks three live payloads. -/
  supply : Supply ctor.mem 3

/-- With the two parsed pushes and exact P2PKH script the checked
handler calls the mapped constructor with a zeroed SHA workspace. -/
theorem callSha {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ array ptr address fresh last ctor,
      ShaCall input.scriptSig.code.val hash signature.data key.data array ptr address fresh
        last ctor := by
  obtain ⟨old, ptr, address, v, array, fresh, t, u, call, out, last, start⟩ :=
    beginSha seq pk size
  obtain ⟨ctor, invoked, text, code⟩ := start.invoke size
  have earlier := start
  obtain ⟨_, _, _, _, _, _, _, _, space, ready, _, slot, tls, ctx, stack, _, view, next⟩ := start
  have stored := stackAtConstructor stack invoked
  have top := invoked.regs.2.2.trans slot
  obtain ⟨result, bytes⟩ := digestAtConstructor space ready invoked
  rw [ready.dst] at ctx
  exact ⟨array, ptr, address, fresh, last, ctor, ⟨old, v, t, u, call, out, earlier⟩, invoked,
    text, code, invoked.tls.trans tls, top, readable (by decide), ctx, invoked.zeros ctx,
    stored, stored.shaInput top (held (by decide)) space, result, bytes,
    scriptAtConstructor (by simp [size]) view invoked, next.path invoked.path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
