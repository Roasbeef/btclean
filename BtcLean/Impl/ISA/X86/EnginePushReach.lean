import BtcLean.Impl.ISA.X86.EnginePushCall

/-!
  # The active x86-64 P2SH branch

  The first allocation supplies a freshly initialized engine. A
  matching locking script makes the constructor load the unlocking
  slice and call IsPushOnlyScript before allocating the script pair.

  Checked claims:
  * The inline hash test sees the original locking bytes and
    selects the nonzero pointer exactly for the P2SH template.
  * On the active path the linked call enters IsPushOnlyScript with
    the selected unlocking slice and the original spills intact.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {live : Word → Prop}
  {sp vm fs script len cap : Word} {pk : List UInt8} {s : State}

private theorem afterSave (saved : Spills m heap sp r script len cap) :
    Spills m (storeLE 8 heap (sp + 184#64) vm) sp r script len cap := by
  constructor <;> simp (disch := decide) only [DisjointRead.read_field]
  exacts [saved.length, saved.capacity, saved.ptr, saved.bp, saved.link, saved.itab,
    saved.fetcher, saved.pk, saved.pkLength, saved.pkCap, saved.tx, saved.index, saved.flags,
    saved.sigCache, saved.hashCache, saved.amount]

/-- The engine pointer and all script arguments are saved when the
constructor pushes the return address for IsPushOnlyScript. -/
def AtPush (p : Permissions) (live : Word → Prop) (sp fs vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  t.pc = btcdAMD64PushOnlyBase ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 192 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
  t.regs 0 = script ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧
  Allocated p live sp vm 440 ∧ Initialized t.mem vm r ∧ readLE t.mem (sp + 184) 8 = vm ∧
  Spills m t.mem sp r script len cap ∧ Preserved live sp 296 m t.mem ∧
  readLE t.mem sp 8 = btcdAMD64NewEngineBase + 680

/-- Pushing the next call link leaves every argument spill untouched. -/
theorem Spills.afterLink (saved : Spills m heap sp r script len cap)
    (link : Word) : Spills m (storeLE 8 heap sp link) sp r script len cap := by
  apply saved.transfer
  intro off n lo fits
  have away : DisjointRead (sp + 0#64) 8 (sp + off) n := by
    apply DisjointRead.atOffsets
    intro i
    have := i.isLt
    rw [BitVec.sub_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [BitVec.add_zero] at away
  exact away.read_store _ _

/-- With P2SH on and the two preliminary policy checks off, a
matching locking script reaches the push-only call with the
original unlocking script, length and capacity. -/
theorem BeforeChecks.toPush (env : Setup p live sp m)
    (ready : BeforeChecks p live sp fs vm m r script len cap s)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (active : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (ctx : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (hash : Script.isPayToScriptHash pk = true) :
    CheckedArrives p s (AtPush p live sp fs vm m r script len cap) := by
  obtain ⟨pc, regs, f, out, tls⟩ := s
  obtain ⟨addr, dst, flags, rsp, bp, tg, lo, hi, segment, fresh, ⟨before, init⟩, args,
    kept⟩ := ready
  dsimp only at addr dst flags rsp bp tg lo hi segment init args kept
  subst pc tls
  have setup := env.after kept
  have read : UserSpan p.readable vm 440 := fresh.1.2.1
  have field : ((readLE out vm 4).truncate 32).zeroExtend 64 = regs 2 := by
    have h := fields_flags (storeLE 440 before vm 0) vm r
    erw [BitVec.add_zero] at h
    rw [init, h, flags]
  obtain ⟨user, ⟨pc, rs, cc, mem, tls⟩, path, dest, same, seg, saved⟩ :=
    reachHash (f := f) (fs := fs) setup.engine.1 setup.engine.2.1 setup.engine.2.2.2
      env.write (by simpa using read.field 0 4 (by decide))
      (by simpa using fresh.2.2.2.flip.field 0 4 (by decide)) rsp dst field
      (by rw [flags]; exact clean) (by rw [flags]; exact push) (by rw [flags]; exact active)
  dsimp only at dest same seg saved
  subst pc rs tls mem
  have stack : Framed out (storeLE 8 out (sp + 184#64) vm) sp 296 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have current := kept.trans (Core.Heap.of_framed stack)
  have image := (env.after current).engine
  have spills := afterSave (vm := vm) args
  have small : pk.length < 2 ^ 64 := by have := ctx.fits; omega
  obtain ⟨_, ⟨pc, rs, flags', mem, tls⟩, test, atTest, _, _, nonzero, same, seg, unchanged⟩ :=
    hashPointer (f := cc) (fs := fs) image.1 image.2.1 env.read rsp spills.pk
      (spills.pkLength.trans size) small (by
        intro candidate
        have access := (ctx.access.lookup 0 (by omega)).2.2.1
        rw [candidate] at access
        exact ⟨access, fun i hi =>
          (current.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi)⟩)
  dsimp only at atTest nonzero same seg unchanged
  subst pc tls mem
  have preserve (i : Nat) (lt : i < 7 ∨ 9 < i) : rs i = regs i :=
    same i (by omega) (by omega) (by omega)
  obtain ⟨_, ⟨pc, cur, flags'', heap, tls⟩, call, entry, top, base, thread, seg, low, high,
    ptr, length, capacity, mem⟩ :=
    callPushOnly (f := flags') (fs := fs) image.1 image.2.1 env.read env.write spills
      ((preserve 4 (by decide)).trans rsp) (nonzero.mpr hash)
      (by rw [preserve 2 (by decide), flags]; exact push)
  dsimp only at entry top base thread seg low high ptr length capacity mem
  subst pc tls heap
  have write : Framed out (storeLE 8 (storeLE 8 out (sp + 184#64) vm) sp
      (btcdAMD64NewEngineBase + 680)) sp 296 := by
    simpa using Framed.write (off := 0) (width := 8) (v := btcdAMD64NewEngineBase + 680)
      (by decide) stack
  refine ⟨user, _, path.trans (test.trans call), rfl, top, base.trans
    ((preserve 5 (by decide)).trans bp), thread.trans ((preserve 14 (by decide)).trans tg),
    rfl, low.trans ((preserve 46 (by decide)).trans lo),
    high.trans ((preserve 47 (by decide)).trans hi), ptr, length, capacity, fresh, ⟨before, ?_⟩,
    ?_, spills.afterLink _, kept.trans (Core.Heap.of_framed write), Scan.read_eight ..⟩
  · intro off n fits
    have eq := write (vm + off) n (by simpa using fresh.2.2.2.flip.field off.toNat n fits)
    rw [← init]
    exact eq
  · have away : DisjointRead sp 8 (sp + 184) 8 := by
      simpa using (show DisjointRead (sp + 0#64) 8 (sp + 184) 8 from
        DisjointRead.atOffsets _ (by decide))
    dsimp only
    rw [away.read_store]
    exact Scan.read_eight ..

end BtcLean.Impl.ISA.X86.NewEngine
