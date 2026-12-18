import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Run

/-!
  # The Core RV64 signature encoding return

  The status pointer is the public script error slot. Success keeps
  the incoming word. Failure writes the DER error code.

  Checked claims:
  * Every admitted vector returns with its caller restored.
  * Both the register and the error field match the independent encoding decision.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}
open BtcLean.Script (Flags)
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex executable kept)
open Scan (Framed)

variable {flags : Flags} {ptr address array : Word} {hash key : List UInt8}
  {s t : State} {n : Nat} {heap : Memory}

open BtcLean.Script BtcLean.Script.Interpreter

/-- The register and the four status bytes agree with the
interpreter. A success preserves the prior status field. -/
def Answer (f : Flags) (xs : List UInt8) (m : Memory) (t : State) : Prop :=
  (checkSignatureEncoding f xs = .ok () ∧ t.regs 10 = 1 ∧
    readLE t.mem 0x4000 4 = readLE m 0x4000 4) ∨
  (checkSignatureEncoding f xs = .error .sigDer ∧ t.regs 10 = 0 ∧
    (readLE t.mem 0x4000 4).truncate 32 = 23)

/-- The checked return restores the caller, reports a matching
encoding result and changes only scratch and the optional status. -/
def Returned (f : Flags) (xs : List UInt8) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ Answer f xs m t ∧
    t.regs 10 = (if allowed f xs then 1 else 0) ∧
    ∃ heap, Framed m heap deleteScratch 336 ∧ t.mem = report heap (allowed f xs)

/-- The precise scratch relation and result bit give the caller's
two observations for the independent encoding decision. -/
theorem observe (writes : Framed m heap deleteScratch 336)
    (mem : t.mem = report heap (allowed flags xs))
    (value : t.regs 10 = (if allowed flags xs then 1 else 0)) :
    Answer flags xs m t := by
  rw [Answer, rule_result, mem, value]
  cases allowed flags xs
  · exact Or.inr ⟨rfl, rfl, (readLE_store32 heap 0x4000 23).trans rfl⟩
  exact Or.inl ⟨rfl, rfl, writes _ _ (away (by decide))⟩

/-- The full RV64 encoding caller returns the independent result
for any consensus word and any bounded vector, including empty. -/
theorem returns_encoding (caller : Caller m) (image : Linked m) (top : r 2 = checkFrame)
    (mode : r 11 = argument flags) (status : r 12 = 0x4000)
    (vector : SignatureHeader (firstSpills m r) (r 10) ptr xs.length)
    (data : 0 < xs.length → PayloadInput m ptr xs) (bound : xs.length ≤ 520)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee)
    (even : r 1 &&& ~~~1 = r 1) :
    Returns permissions ⟨coreRV64CheckSignatureEncodingBase, r, m⟩
      (Returned flags xs r m) := by
  obtain ⟨u, path, exit, live, heap, writes, saved, last⟩ :=
    run caller image top mode status vector data bound cell guard
  have keep := reported (allowed flags xs) saved ((writes _ _ (away (by decide))).trans guard)
  rw [← last] at keep
  obtain ⟨pre, t, steps, ret, final, pc, regs, value, mem⟩ :=
    epilogue ⟨path.mapped caller.1 caller.2.2, caller.2⟩ live keep.1 top even keep.2 exit
  exact ⟨pre, t, path.trans steps, ret, final, pc, regs,
    observe writes (mem.trans last) value, value, heap, writes, mem.trans last⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
