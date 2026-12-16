import BtcLean.Impl.ISA.X86.VerifyUnlockHashLayout
import BtcLean.Impl.ISA.X86.VerifyUnlockHashRequest

/-!
  # The x86-64 P2PKH caller at the digest buffer return

  The new link selects the 20-byte reader size class after the
  temporary release. The deterministic response supplies writable
  space. The handler has not yet initialized or filled this buffer.

  Checked claims:
  * For two complete unlocking pushes the original verifier reaches
    the 20-byte request and receives the disjoint result storage.
  * The signature, both key copies and remaining script survive
    at EvalScript+2675, with the digest header still empty.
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

open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.TokenizerImages

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked invocation and response preserve the three original
payloads and the locking suffix. The new buffer has its own storage. -/
def WithBuffer (sig hash signature key : List UInt8) : Prop :=
  let m := Split.memory sig (Script.payToPubKeyHashScript hash)
  let rest := 20 :: (hash ++ [136, 172])
  ∃ old ptr address v array fresh t u call out,
    let items := [(ptr, signature), (address, key), (fresh, key)]
    let keep := withRegion (withItems live items) array 96
    DupPrefix permissions live respond 0 move sp low 0x6000 0xc0ffee src
      (src + word sig.length) data (data + 25) registers .unknown m sig (169 :: rest) old 2
        [(ptr, signature), (address, key)] v ∧
    CopiedKey permissions live respond 0 move sp low 0x6000 0xc0ffee data (data + 25)
      registers m (169 :: rest) signature key old ptr address array fresh v t ∧
    CheckedTrace permissions t u ∧
    HashEntry permissions live 0 sp low 0x6000 0xc0ffee data (data + 25)
      registers m rest signature key old ptr address array fresh v t u ∧
    Eval.Hash.Requested permissions 0 sp 0x6000 array u call ∧
    respond call = some out ∧ GetOp.Resumes keep call out ∧
    StackCopy.DataAllocation keep permissions (out.regs 0) 20 ∧
    out.pc = coreAMD64EvalScriptBase + 2675 ∧ out.fsBase = 0x6000 ∧
    out.regs 4 = sp ∧ out.regs 5 = sp + 1840 ∧ out.regs 3 = 20 ∧
    out.regs 13 = array + 48 ∧ out.regs 14 = 20 ∧ out.regs 12 = u.regs 12 ∧
    out.regs 0 = reader 20 ∧ out.mem = call.mem ∧ Supply out.mem 3 ∧
    Core.Output.Header out.mem (sp + 960#64) 0 0 0 ∧
    MainStack permissions live out.mem sp array 4 items ∧
    Core.ScriptRange out.mem (data + 2) (data + 25) rest ∧
    ∀ flags checker, Script.eval flags .base checker 0 sig [] = .ok [key, signature]

/-- The linked P2PKH caller obtains fresh 20-byte result storage
without losing any of the stack data or unread script bytes. -/
theorem acquire {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    WithBuffer input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨old, ptr, address, v, array, fresh, t, u, path, copy, run, entry, _,
    _, _, _, _, _, _, _, _, _, eval⟩ := enterHash seq pk size
  have init := Split.supply ((Spend.keyHashLength size).le.trans (by decide))
    (sig := input.scriptSig.code.val)
  obtain ⟨space, ready⟩ := digestSpace init seq path copy
  obtain ⟨call, req, stack, view⟩ := entry.request copy run
  have reply := digestAt req.pc req.top req.link req.size
  let keep := withRegion (withItems live
      [(ptr, signature.data), (address, key.data), (fresh, key.data)]) array 96
  have abi := VerifyPairExample.resumed keep call (reader 20)
  obtain ⟨pc, rsp, thread, saved, _⟩ := id abi
  rw [req.top, req.link] at pc
  rw [req.top, BitVec.sub_add_cancel] at rsp
  obtain ⟨bp, len, src, width, obj⟩ := req.saved
  exact ⟨old, ptr, address, v, array, fresh, t, u, call, _, path, copy, run, entry, req,
    reply, abi, space, pc, thread.trans req.tls, rsp, (saved 5 (by decide)).trans bp,
    (saved 3 (by decide)).trans len, (saved 13 (by decide)).trans src,
    (saved 14 (by decide)).trans width, (saved 12 (by decide)).trans obj,
    rfl, rfl, (ready.path run).path (t := call) req.path, req.empty, stack, view, eval⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
