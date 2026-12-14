import BtcLean.Impl.ISA.RV64.EnginePushCall
import BtcLean.Impl.ISA.RV64.EnginePushAccess

/-!
  # From P2SH flags to the linked RV64 unlocking scan

  The script pair does not exist yet. The engine and original
  argument spills must remain intact while the constructor inspects
  the locking script and chooses the push-only call.

  Checked claims:
  * The independent P2SH predicate supplies the nonzero hash
    pointer and the constructor calls the linked scanner with the
    original unlocking slice, allocated engine and frame intact.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r args : Nat → Word} {live : Word → Prop}
  {sp vm script len cap : Word} {sig pk : List UInt8}

open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {s : State}

/-- The scanner receives the unlocking script. The caller retains
the initialized engine, its pointer and the original arguments. -/
def AtPush (p : Permissions) (live : Word → Prop) (sp vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  t.pc = btcdRV64PushOnlyBase ∧ t.regs 1 = btcdRV64NewEngineBase + 582 ∧
  t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = script ∧ t.regs 11 = len ∧
  t.regs 12 = cap ∧ Allocated p live sp vm 440 ∧ Initialized t.mem vm r ∧
  readLE t.mem (sp + 192) 8 = vm ∧ Spills t.mem sp r script len cap ∧
  Preserved live sp 296 m t.mem

/-- An enabled P2SH match with CLEANSTACK and SIGPUSHONLY off
calls the push-only helper on the original unlocking slice. -/
theorem BeforeChecks.toPush (env : Setup p live sp m)
    (ready : BeforeChecks p live sp vm m r script len cap s)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (active : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (ctx : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (hash : Script.isPayToScriptHash pk = true) :
    CheckedArrives p s (AtPush p live sp vm m r script len cap) := by
  obtain ⟨pc, regs, out⟩ := s
  obtain ⟨addr, dst, flags, rsp, tg, fresh, ⟨before, init⟩, args, kept⟩ := ready
  dsimp only at addr dst flags rsp tg init args kept
  subst pc
  have setup := env.after kept
  have flag : DataAccess p.readable vm 4 := by
    simpa using Spend.rvSlot (off := 0) (n := 4) fresh.1.2.1 fresh.2.2.1
      (by decide) (by decide) (by decide)
  obtain ⟨⟨pc, rs, heap⟩, path, dest, top, thread, skip, saved⟩ :=
    reachHash setup.engine.1 setup.engine.2.1 setup.engine.2.2.2 env.write env.aligned flag
      (by simpa using fresh.2.2.2.flip.field 0 4 (by decide)) rsp dst
      (by rw [init, fields_flags, flags]) (by rw [flags]; exact clean)
      (by rw [flags]; exact push) (by rw [flags]; exact active)
  dsimp only at dest top thread skip saved
  subst pc heap
  have stack : Framed out (storeLE 8 out (sp + 192) vm) sp 296 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have current := kept.trans (Core.Heap.of_framed stack)
  have image := (env.after current).engine
  have spills : Spills (storeLE 8 out (sp + 192) vm) sp r script len cap := by
    apply args.transfer
    intro off n fits band
    apply DisjointRead.read_field
    intro i
    have := i.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 8 ≤ (2 ^ 64 - 192 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  have small : pk.length < 2 ^ 64 := by have := ctx.fits; omega
  obtain ⟨⟨pc, cur, mem⟩, test, atTest, base, g, _, flags', _, nonzero, unchanged⟩ :=
    hashPointer image.1 image.2.1 env.read env.aligned top spills.pk
      (spills.pkLength.trans size) small (by
        intro candidate
        have access := (ctx.access.lookup 0 (by omega)).2.2.1
        rw [candidate] at access
        exact ⟨access, fun i hi =>
          (current.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi)⟩)
  dsimp only at atTest base g flags' nonzero unchanged
  subst pc mem
  obtain ⟨t, call, entry, link, spEq, thread', buf, length, capacity, mem⟩ :=
    callPushOnly image.1 image.2.1 env.read env.aligned base (nonzero.mpr hash)
      (by rw [flags']; exact skip) spills
  refine ⟨t, path.trans (test.trans call), entry, link, spEq,
    thread'.trans (g.trans (thread.trans tg)), buf, length, capacity, fresh, ?_⟩
  rw [mem]
  refine ⟨⟨before, ?_⟩, Scan.read_eight .., spills, current⟩
  intro off n fits
  rw [← init]
  exact stack _ _ (by simpa using fresh.2.2.2.flip.field off.toNat n fits)

end BtcLean.Impl.ISA.RV64.NewEngine
