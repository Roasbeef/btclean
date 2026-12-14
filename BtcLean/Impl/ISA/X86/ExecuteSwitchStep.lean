import BtcLean.Impl.ISA.X86.ExecuteSwitchRestore

/-!
  # Returning from the first script to the next Step

  The checked path starts at the return from DropN. The only condition
  on that return's error is the one already established by DropN.

  Checked claims:
  * The locking script uses the second header and the saved tokenizer pointer.
  * After the copy, Step returns false and nil and the loop calls it again.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed Fresh)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word} {f : Flags}
  {sp vm pair fs data len cap : Word} {s t u : State}


open RV64.Execute (Plain)

variable {bp ra g : Word} {bytes : List UInt8}

private theorem small {a : Word} {n : Nat} (gap : DisjointRead sp 440 a n) :
    DisjointRead sp 320 a n := fun i hi => le_trans (by decide) (gap i hi)

private theorem lockImage {addr : Word} {code : Array (BitVec 8)}
    (method : Mapped addr code m) (ex : UserSpan p.executable addr code.size)
    (frame : UserSpan p.writable sp 440) (write : UserSpan p.writable vm 440)
    (data len cap : Word) :
    Mapped addr code (lockTemp m sp vm data len cap) ∧
    Mapped addr code (lockReceiver m sp vm data len cap) := by
  have safe := missesText write ex
  have image := (scratch_framed (lockIndex m vm) sp data len cap).mapped
    (small (missesText frame ex)) ((lockIndex_framed _ _).mapped safe method)
  exact ⟨image, (lockCopy_framed _ sp vm).mapped (safe.storeField 176 88 (by decide)) image⟩

/-- From the ignored DropN error, the index-zero engine switches
to its nonempty locking script and reenters Step at index one. -/
theorem switchAt {protect : Word → Prop}
    (dropped : Dropped protect heap sp fs g s)
    (access : StepAccess p sp vm g data bytes)
    (write : UserSpan p.writable vm 440)
    (array : UserSpan p.readable pair 48) (apart : DisjointRead vm 440 pair 48)
    (method : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep s.mem)
    (loop : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop s.mem)
    (exec : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (saved : SavedCalls s.mem sp vm bp ra) (plain : Plain s.mem vm 0)
    (headers : readLE s.mem (vm + 128) 8 = pair)
    (slice : SliceAt s.mem (pair + 24) data len cap)
    (nonempty : len ≠ 0) (version : readLE s.mem (vm + 80) 2 = 0)
    (dest : readLE s.mem (sp + 360) 8 = vm + 176)
    (flag : DisjointRead vm 440 btcdAMD64Barrier 4)
    (disabled : readLE s.mem btcdAMD64Barrier 4 = 0) :
    CheckedArrives p s (AtLock s.mem sp fs vm g data len cap) := by
  obtain ⟨pc, rs, flags, mem, tls⟩ := s
  obtain ⟨addr, stack, _, thread, seg, low, high, _⟩ := dropped
  dsimp only at addr stack thread seg low high method loop saved plain headers slice
  dsimp only at version dest disabled ⊢
  subst pc tls
  obtain ⟨initial, ⟨pc, a, fl, out, tls⟩, run, addr, top, reg, seg, lo, hi, src, same⟩ :=
    prepareLock (f := flags) (fs := fs) access write array apart method saved plain headers
      slice nonempty version stack low high
  dsimp only at addr top reg seg lo hi src same
  subst pc out tls
  have step := lockImage method access.step access.write write data len cap
  have code := lockImage loop exec access.write write data len cap
  have temp := scratch_framed (lockIndex mem vm) sp data len cap
  have reset := lockIndex_framed mem vm
  have gap : DisjointRead sp 320 (sp + 360) 8 := by
    simpa using (show DisjointRead (sp + 0#64) 320 (sp + 360) 8 from
      DisjointRead.atOffsets _ (by decide))
  obtain ⟨_, ⟨pc, b, fl', out, tls⟩, move, addr, rsp, g', seg, lo', hi', same⟩ :=
    copyTemp (f := fl) (fs := fs) step.1 access.step (missesText write access.step) write
      access.read access.apart access.barrier
      ((temp _ _ (small access.stackFlag)).trans ((reset _ _ flag).trans disabled)) top src
      ((temp _ _ gap).trans ((reset _ _ (access.apart.flip.field 360 8 (by decide))).trans dest))
  dsimp only at addr rsp g' seg lo' hi' same
  subst pc out tls
  obtain ⟨_, v, tail, entry, sp', bp', ptr, tg, segment, l, h, memory⟩ :=
    callLock (f := fl') (fs := fs) access step.2 code.2 exec
      (saved.lock access.apart data len cap) rsp (lo'.trans lo) (hi'.trans hi)
  exact ⟨initial, v, (run.trans move).trans tail, entry, sp', bp', ptr,
    tg.trans (g'.trans (reg.trans thread)), segment, l, h, memory⟩

end BtcLean.Impl.ISA.X86.Execute
