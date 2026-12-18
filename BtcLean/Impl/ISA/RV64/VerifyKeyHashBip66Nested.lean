import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Frame

/-!
  # The nested RV64 BIP66 return

  The selected vector pointers originate at the checked prologue.
  Only the status word can change outside the released scratch
  region after the strict helper returns.

  Checked claims:
  * Both strict decisions reach the appropriate epilogue with their saved words.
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

/-- At the selected epilogue the result is fixed, the caller's
registers can be restored and only scratch and the optional error
field have changed. -/
def Ready (r : Nat → Word) (m : Memory) (ok : Bool) (s : State) : Prop :=
  Exit ok s ∧ EncodingLive r s.regs ∧ ∃ heap,
    Framed m heap deleteScratch 336 ∧ EncodingSaved r heap ∧ s.mem = report heap ok

/-- If the caller selected DERSIG, it uses the exact live vector,
retires the nested return and tests the returned bit. -/
theorem nested (caller : Caller s.mem) (image : Linked s.mem)
    (selected : Selected flags ptr xs.length s) (need : required flags xs.length = true)
    (live : EncodingLive r s.regs) (save : EncodingSaved r s.mem)
    (data : PayloadInput s.mem ptr xs)
    (cell : readLE s.mem 0xd04a98 8 = 0x6028) (guard : readLE s.mem 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions s (Ready r s.mem (allowed flags xs)) := by
  rw [Selected, ite_eq_left need] at selected
  obtain ⟨pc, link, first, limit, mode, status⟩ := selected
  obtain ⟨_, readable, source, apart⟩ := data
  have range : Core.ScriptRange s.mem (s.regs 10) (s.regs 11) xs := by
    rw [first, limit]
    exact source
  have gap : DisjointRead frame 32 (s.regs 10) xs.length := by
    rw [first]
    exact apart _ _ (kept (by decide))
  rw [← first] at readable
  obtain ⟨pre, back, path, _, ret, site, keep, value, mem⟩ :=
    returns image live.1 range readable gap cell guard (by rw [link]; decide)
  rw [← pc] at path
  have trace : CheckedTrace permissions s back := path.tail ret
  have current : Caller back.mem := ⟨trace.mapped caller.1 caller.2.2, caller.2⟩
  obtain ⟨regs, word, err⟩ := restored live mode status keep
  obtain ⟨t, steps, exit, hold, final⟩ := resume current regs word err value
  rw [← site.trans link] at steps
  have writes : Framed s.mem back.mem frame 32 := mem.symm ▸ spills_frame s.mem s.regs
  rw [allowed, ite_eq_left need]
  exact ⟨t, trace.trans steps, exit, hold, back.mem, inside writes,
    keepSaved save writes (away (by decide)), final⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
