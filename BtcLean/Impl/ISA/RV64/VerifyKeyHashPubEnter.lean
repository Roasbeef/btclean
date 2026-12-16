import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubCall

/-!
  # From the RV64 hash return to the actual key parser

  The checked public key verifier enters with the checker copies.
  The same path reads the leading byte, chooses the length and
  follows the context pointer to the service entry.

  Checked claims:
  * The checker invokes the verifier with the returned hash.
  * The parser reads the original key and the whole caller frame survives.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

/-- The invocation of the public key verifier and the call from
that invocation to the key parser are connected by checked steps. -/
structure AtPubParse (key : List UInt8) (s v t : State) : Prop where
  /-- The checker reaches this invocation. -/
  dispatch : CheckedTrace permissions s v
  /-- The actual verifier starts at its linked address. -/
  pc : v.pc = coreRV64PubKeyVerifyBase
  /-- Dispatch has not changed the caller's bytes. -/
  mem : v.mem = s.mem
  /-- The verifier must return to the caller's next instruction. -/
  link : v.regs 1 = coreRV64CheckECDSASignatureBase + 342
  /-- The stack pointer still names the checker's frame. -/
  top : v.regs 2 = deleteFrame
  /-- Dispatch preserves the caller's guard and unspilled registers. -/
  kept : CheckerLive s.regs v.regs
  /-- The three ABI arguments read back as the original test. -/
  test : pubKeyTest v = returnedTest s
  /-- The prologue, size selection and context loads lead to the call. -/
  path : CheckedTrace permissions v t
  /-- The SEC1 parser has its exact PC, return address and arguments. -/
  entry : PubParseEntry v.regs key t
  /-- Only the seven spill words have been written. -/
  writes : t.mem = pubSave s.mem v.regs
  /-- The original key bytes lie at the parser's input pointer. -/
  bytes : Core.ScriptRange t.mem (t.regs 12) (t.regs 12 + word key.length) key

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The post-hash checker calls the SEC1 service on exactly the
public key supplied by the second unlocking push. -/
theorem CheckerResumed.parse
    (h : CheckerResumed hash signature key ptr address array r q digest s)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key) :
    ∃ v t, AtPubParse key s v t := by
  cases key with
  | nil => exact False.elim shape
  | cons tag rest =>
    have image := h.memory.inputs.image
    obtain ⟨v, dispatch, site, same, link, pub, dst, vec, live, test⟩ := h.dispatch size
    have here := image.trace dispatch
    obtain ⟨mapped, ex, _⟩ := here.pubKey size
    have copy := h.memory.bytes
    rw [← same] at copy
    obtain ⟨a, start, pc, args, first, one, saved⟩ :=
      pubStart (tag := tag) mapped ex live.1 pub dst vec copy.opcode (here.header size).2
        (by rw [same]; exact h.memory.inputs.guard)
    rw [← site] at start
    obtain ⟨b, pick, loc, ready, width, unchanged⟩ :=
      pubWidth (start.mapped mapped ex.2) ex args first one shape
    rw [← pc] at pick
    have prefixPath : CheckedTrace permissions v b := start.trans pick
    obtain ⟨got, slot, _⟩ := (here.trace prefixPath).context size
    obtain ⟨t, call, entry, restMem⟩ :=
      pubParseCall (prefixPath.mapped mapped ex.2) ex ready width got slot
    rw [← loc] at call
    have written := restMem.trans (unchanged.trans saved)
    have kept : CheckerLive s.regs v.regs := by
      obtain ⟨_, _, gp, tp, s8, s9, s10, s11⟩ := h.live
      rw [CheckerLive, gp, tp, s8, s9, s10, s11]
      exact live
    refine ⟨v, t, dispatch, site, same, link, live.1, kept, test, prefixPath.trans call, entry,
      by rw [written, same], ?_⟩
    rw [entry.2.2.2.2.1, written]
    have bound := keyCopyLength shape
    exact copy.after fun _ lt => (pubSave_frame _ _).byte
      (n := 65) (away (by decide)) (lt.trans_le (by omega))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
