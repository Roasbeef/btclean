import BtcLean.Impl.ISA.RV64.EnginePushMark
import BtcLean.Impl.ISA.RV64.EnginePushReturn

/-!
  # Allocating the script pair after a matching RV64 P2SH test

  The constructor clears the first allocation, checks the selected
  unlocking script, sets the P2SH marker and requests storage for
  the two slice headers.

  Checked claims:
  * The linked constructor reaches the script-pair allocation
    with the marker set and the other initialized fields intact.
  * The selected script, caller link, engine pointer and protected
    reads survive both the helper and the marker store.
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

variable {respond : State → Option State} {s : State}

/-- The second allocation request has the exact script-pair type,
the marked engine and all original caller arguments. -/
def AtMarkedPair (p : Permissions) (live : Word → Prop) (sp vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  ObjectCall p sp (r 27) (btcdRV64NewEngineBase + 682) btcdRV64ScriptPairTypeBase
    btcdRV64ScriptPairType 48 t ∧ Allocated p live sp vm 440 ∧ Marked t.mem vm r ∧
  readLE t.mem (sp + 192) 8 = vm ∧ Spills t.mem sp r script len cap ∧
  Preserved live sp 296 m t.mem

/-- After a successful push-only scan, the marker store preserves
the other initialized bytes and the spilled script arguments. -/
theorem AfterPush.requestPair (env : Setup p live sp m)
    (done : AfterPush p live sp vm m r script len cap s) :
    CheckedArrives p s (AtMarkedPair p live sp vm m r script len cap) := by
  obtain ⟨pc, rs, heap⟩ := s
  obtain ⟨addr, top, thread, yes, fresh, init, slot, args, kept⟩ := done
  dsimp only at addr top thread yes init slot args kept
  subst pc
  have setup := env.after kept
  obtain ⟨t, path, dest, link, stack, tg, ty, mem⟩ :=
    markHash setup.engine.1 setup.engine.2.1 (fresh.apart setup.engine.2.2.1)
      setup.jump.1 setup.jump.2.1 (fresh.apart setup.jump.2.2.1)
      env.read env.aligned fresh.2.1 fresh.2.2.1 slot top yes
  have marked : Framed heap t.mem vm 440 := by
    rw [mem]
    exact Framed.write (by decide) (fun _ _ _ => rfl)
  have current := fresh.preserved kept marked
  have ready := env.after current
  refine ⟨t, path, ⟨dest, link, stack, tg.trans thread, ty, ready.allocator.1,
    ready.allocator.2.1, ready.pairType.1, ready.pairType.2.1, ?_⟩, fresh, ⟨heap, init, ?_⟩,
    (marked _ _ (fresh.2.2.2.field 192 8 (by decide))).trans slot,
    args.afterEngine fresh.2.2.2 marked, current⟩
  · have obs := Text.readText (by decide +kernel) ready.pairType.1 0 8 (by decide +kernel)
    rw [BitVec.add_zero] at obs
    rw [ty, obs]
    decide +kernel
  · intro off n fits
    rw [mem]

/-- With P2SH active, a matching locking script and a bounded
push-only unlocking script, the constructor reaches the second
allocation with the engine marked for P2SH. CLEANSTACK, SIGPUSHONLY
and the write barrier are off. The scanner frame misses the first
allocation, and the ordinary parser inputs and scanner image are live. -/
theorem requestScriptsHash {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count sig.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (active : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (stack : r 2 = sp + 200)
    (runtime : ObjectRuntime p live respond ⟨btcdRV64NewEngineBase, r, m⟩ sp (r 27)
      (btcdRV64NewEngineBase + 226) btcdRV64EngineTypeBase btcdRV64EngineType 440)
    (apart : ∀ vm t, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t →
      DisjointRead (child sp) 248 vm 440)
    (free : StackClear live sp)
    (image : ParserImage p live m sp (r 27)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk)
    (size : r 11 = word pk.length) (hash : Script.isPayToScriptHash pk = true)
    (bound : sig.length ≤ 10000) (valid : Script.isPushOnly sig = true) :
    ∃ vm t, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t ∧
      AtMarkedPair p live sp vm m r e.script (word sig.length) e.cap t := by
  have nonempty : r 11 ≠ 0 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at hash
    rw [size, hash.1.1.1]
    decide
  have room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat := by
    have low := first.access.layout.read.1
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top sp)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child sp).toNat + 224) % 2 ^ 64 = sp.toNat at eq
    change _ < (sp.toNat + 128) % 2 ^ 64
    omega
  obtain ⟨vm, t, path, ready⟩ :=
    prepareChecks env e (.inr nonempty) stack first.access.guard room runtime
  obtain ⟨u, select, call⟩ := ready.toPush env clean push active second size hash
  obtain ⟨_, v, run, _, ret, done⟩ :=
    call.run env image scanner free (apart vm t path) first bound valid
  obtain ⟨w, tail, marked⟩ := done.requestPair env
  exact ⟨vm, w, path.append (select.trans ((run.tail ret).trans tail)), marked⟩

end BtcLean.Impl.ISA.RV64.NewEngine
