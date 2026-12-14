import BtcLean.Impl.ISA.X86.VerifyPairRelease

/-!
  # Returning after both x86-64 stack items are destroyed

  Both iterations resume at the same address. Once the cursor is
  at the final entry, the epilogue reads the saved capacity and calls
  the deallocator with the base and extent of the array.

  Checked claims:
  * The three ordered releases end in a checked verifier RET.
  * The saved verdict and all live reads outside the spills survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp fs canary ret array ptr address buf cap err code : Word} {ok : Bool}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {n k : Nat}

/-- The two checked payload deletes precede the 48-byte array delete,
its exact ABI response and the verifier's checked return. -/
def ViaPairDelete (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp array ptr address : Word) (n k : Nat) (s : State) (post : State → Prop) : Prop :=
  ∃ u back, ViaPayloads p live response base sp array ptr address n k s u ∧
    ViaDelete p live response base sp 836 array 48 u back ∧ Returns p back post

/-- The main stack destructor frees the two payloads, releases the
array at its exact size and returns the saved verdict to the caller.
No final read needs any of the three retired allocations. -/
theorem finishPair (env : Cleanup p live base sp s.fsBase canary ret r s.mem)
    (entry : s.pc = base + 750) (state : Leaving sp array (array + 48) ok s.regs)
    (owned : PairOwned p live array ptr address n k)
    (apart : DisjointRead (sp + 1864#64) 104 array 48)
    (capacity : readLE s.mem (sp + 2000#64) 8 = array + 48)
    (first : Core.Output.Header s.mem array ptr (ptr + word n) (ptr + word n))
    (second : Core.Output.Header s.mem (array + 24) address (address + word k)
      (address + word k))
    (runtime : PairReleases p live response base sp array ptr address n k s) :
    ViaPairDelete p live response base sp array ptr address n k s (fun t =>
      t.pc = ret ∧ t.fsBase = s.fsBase ∧ GetOp.Restored r t.regs ∧
      t.regs 0 = answer ok ∧ Retained live sp s.mem t.mem) := by
  obtain ⟨⟨pc, rs, f, heap, tls⟩, via, thread, leave, cursor, next, same⟩ :=
    releaseBoth env entry state owned apart first second runtime
  obtain ⟨_, left, atFirst, right, atEnd⟩ := id via
  have release := (runtime.2 _ left atFirst).2 _ right atEnd owned.spans.2.2.2.2.2
  dsimp only at atEnd thread leave cursor next same
  subst pc tls
  have limit := (same.slot env.frame 2000#64 (by decide) (by decide)).trans capacity
  have nonnull := owned.2.2.2.1.1.1
  obtain ⟨_, call, path, args, bp, result⟩ :=
    dropPair (f := f) (fs := s.fsBase) next.code.1 next.access next.write leave cursor
      nonnull limit next.target next.code.2.1
  obtain ⟨back, last, returned⟩ :=
    Cleanup.finishArray next same path args bp result nonnull release
  exact ⟨_, back, via, last, returned⟩

end BtcLean.Impl.ISA.X86.Verify
