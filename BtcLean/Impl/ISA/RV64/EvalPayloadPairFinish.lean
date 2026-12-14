import BtcLean.Impl.ISA.RV64.EvalPayloadPairResult
import BtcLean.Impl.ISA.RV64.EvalPayloadAfterAppend
import BtcLean.Impl.ISA.RV64.EvalPayloadPush

/-!
  # Returning from two RV64 pushes with both stack entries intact

  At the end of the script the interpreter has three owned vector
  allocations on the main stack and a separate reader buffer. Only
  the reader remains to be freed by EvalScript.

  Checked claims:
  * The last limit check sees two items and no alternate items.
  * The linked code releases the reader at its actual capacity.
  * The guard and saved registers survive cleanup and the caller
    sees both stack entries in order.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (beforeMove bothArrays afterMove)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap n k j : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes payload : List UInt8}

/-- A successful interpreter return with both stack entries, the
original caller's registers and the specified status writes. -/
def PairSuccess (live : Word → Prop) (r : Nat → Word) (sp ptr array addr : Word)
    (bytes payload : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧
    PairResult live r sp ptr array addr bytes payload m t.mem

/-- Once two pushes have consumed the whole script, the interpreter
passes its stack check, releases its reader and returns success.
Neither payload depends on any released storage. -/
theorem finishPair
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m base sp guard data (op :: tail).length)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (first : Heap.Fresh live p.readable p.writable 0 0 ptr bytes.length)
    (reader : Heap.Fresh (withBuffer live ptr bytes.length) p.readable p.writable 0 0 dest cap)
    (larger : Heap.Fresh (beforeMove (appending live ptr dest bytes.length cap) fresh 1)
      p.readable p.writable 0 0 array 48)
    (last : Heap.Fresh (bothArrays (appending live ptr dest bytes.length cap) fresh array 1)
      p.readable p.writable 0 0 addr item.data.length)
    (pair : Pair v.mem (r 10) sp dest ptr array addr cap bytes item.data)
    (state : AfterAppend p live base sp guard canary cursor stop r item m v)
    (endAt : ScriptRange v.mem (cursor + word item.byteSize) stop [])
    (runtime : Releases p (retainedPair live sp ptr array addr bytes.length item.data.length)
      response base sp dest cap v) :
    ∃ back, ViaDelete p (retainedPair live sp ptr array addr bytes.length item.data.length)
      response base sp dest cap v back ∧
      Returns p back (PairSuccess live r sp ptr array addr bytes item.data m) := by
  obtain ⟨pc, rs, mem⟩ := v
  have loc := state.pc
  dsimp only at loc
  subst pc
  obtain ⟨top, gp, tp, stack, _, err⟩ := state.held
  obtain ⟨_, saved, same⟩ := state.saved
  dsimp only at stack
  have header := pair.1
  rw [← stack] at header
  have finish : cursor + word item.byteSize = stop :=
    BitVec.eq_of_toNat_eq (by simpa using endAt.span.symm)
  have pos := state.position.trans (finish.trans state.endReg.symm)
  have capacity := pair.2.2.2.1.2.2
  rw [BitVec.add_assoc] at capacity
  have cell := copy.copy.cell.2.2
  rw [BitVec.add_assoc] at cell
  have safe := writableApart copy.copy.write prog.ready.exec.2
  obtain ⟨back, via, before, final, trace, ret, step, link, abi, ok, stable⟩ :=
    returns_boundedPush (count := 2) (regs := rs) prog.ready.exec prog.access prog.stack
      prog.link prog.outputs.2.2 state.alt state.last saved state.image
      (pairPrior ptr array addr bytes.length item.data.length copy.reserved.image safe)
      state.del state.fetch (callerAligned env.aligned)
      (pairPrior _ _ _ _ _ env.caller (belowReader _)) state.check
      (pairPrior _ _ _ _ _ copy.cell cell) (pairPrior _ _ _ _ _ env.key copy.copy.key.2.2.2.1)
      same top gp tp err (stack.symm ▸ copy.copy.stackVec.2.1)
      (stack.symm ▸ copy.copy.stackVec.2.2.2.1) state.inv state.read header.1 header.2.1
      (by decide) pos state.depth pair.2.2.2.1.1 reader.1.1 capacity runtime
  exact ⟨back, via, before, final, trace, ret, step, link, abi, ok,
    pairResultAfter copy state.prior pair first reader larger last stable⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
