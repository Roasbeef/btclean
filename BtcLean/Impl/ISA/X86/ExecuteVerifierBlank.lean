import BtcLean.Impl.ISA.X86.ExecuteVerifierFields
import BtcLean.Impl.ISA.X86.ExecuteBaseRecord

/-!
  # The x86-64 verifier result buffer

  Checked claims:
  * Both parser branches clear the same 112 bytes of caller storage.
    The checked vector stores preserve all registers and live reads.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

open RV64.NewEngine (clear_adjacent)

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem nextStore {n : Nat} {site base : Word} {image : Array (BitVec 8)}
    {post : State → Prop} (mapped : Mapped base image m)
    (safe : DisjointRead sp 112 base image.size) (fits : n ≤ 112)
    (step : Mapped base image (storeLE n m sp 0) →
      CheckedArrives p ⟨site, r, f, storeLE n m sp 0, fs⟩ post) :
    CheckedArrives p ⟨site, r, f, storeLE n m sp 0, fs⟩ post :=
  step (mapped.afterStore n 0 (fun j hj => fits.trans (safe j hj)))

local macro "continueBlank " mapped:ident safe:ident : tactic =>
  `(tactic|
    (apply nextStore $mapped $safe (by decide)
     intro current
     x86_block current))

/-- Seven zeroing stores used on the success path. -/
def successStores := isa_region btcdAMD64ParseBaseSigVerifier 257 34

/-- Both linked clear sequences set every byte of the result to zero.
Only the register naming the caller's record changes between paths. -/
theorem blankResult {site : Word} (ok : Bool)
    (image : Mapped site (if ok then successStores.val else recordCode) m)
    (ex : UserSpan p.executable site 34)
    (resume : (site + 34).toNat < 2 ^ 47)
    (write : UserSpan p.writable sp 112) (dest : r (if ok then 9 else 2) = sp)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨site + 0, r, f, m, fs⟩ (fun t =>
      t.pc = site + 34 ∧ t.regs = r ∧ t.fsBase = fs ∧ t.mem = storeLE 112 m sp 0) := by
  have safe := missesText write ex
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at image dest
  all_goals
    x86_block image
    simp only [zeroAdd, addZero, dest, lo, hi]
    refine ⟨by simpa using write.field 0 16 (by decide), ?_⟩
    erw [clear_adjacent _ sp 8 8 (by decide)]
    iterate 5
      continueBlank image safe
      simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
      refine ⟨Spend.xSlot write (by decide), ?_⟩
      erw [clear_adjacent _ sp _ 8 (by decide), clear_adjacent _ sp _ 8 (by decide)]
    continueBlank image safe
    simp only [zeroAdd, dest, lo, hi, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), resume, _, .refl, rfl, rfl, rfl, ?_⟩
    erw [clear_adjacent _ sp _ 8 (by decide), clear_adjacent _ sp _ 8 (by decide)]

end BtcLean.Impl.ISA.X86.Execute
