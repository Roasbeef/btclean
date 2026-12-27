import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Next
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Loop
import BtcLean.Impl.ISA.X86.Chain.TokenWalk.Call

/-!
# The loop of Core's witness count for an input on x86-64

Each round reads one token. The script only has pushes, so every call of the
reader succeeds and the vector gets the data of the push.

Checked claims:

* `inputRound`: one round leaves fewer bytes.
* `inputLoop`: the loop goes to the end of the script. Then the vector has the
  data of the last push.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ScriptPlaced changes_copy changes_frozen inputCost keeps_copy
  room_fewer taken_part vector_still)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script (isPushOnly isPushOnly_eq_isSome pushOnlyLastData)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s x : Word}
  {r u : Nat → Word} {g : Flags} {sig lock rest : List UInt8} {witness : List (List UInt8)}
  {flags : Script.Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem inputRound (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock x witness m) (pushes : isPushOnly sig = true)
    (more : rest ≠ []) (now : InputWalk p H fs r sig m s rest u heap)
    (u6 : u 6 = s + BitVec.ofNat 64 sig.length) {post : State → Prop}
    (next : ∀ tail q g out, tail.length < rest.length → InputWalk p H fs r sig m s tail q out →
      q 0 = readLE out (r 4 - 176#64) 8 → q 6 = readLE m (r 7 + 28#64) 4 →
      Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 422#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 392#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨u4, u3, u5, u14, df⟩, u12, u13, saved, empty, data, ptr, b, c, walk⟩ := now
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have stack := site.stack
  have taken := site.taken
  have sigAt := site.sigAt
  have mine : H.Owned m (r 4 - 4392#64) 4392 := taken_part taken (by region)
  have code' := saved.code .countWitnessSigOps
  replace empty := fun _ : Unit => empty
  x_run code' 413
  refine leads_pause (known := fun mid => Changes [(r 4 - 192#64, 8)] heap mid ∧
    readLE mid (r 4 - 192#64) 8 = 8555357#64) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, ret⟩
  have slot : Owned (reads p) (writes p) 8 (r 4 - 192#64, 8) := by region
  have walk := walk_after walk stores (by region) slot.write mine (by region) (by region)
    (by region)
  have saved := saved.copied host (changes_frozen (p := user p) stores (by simpa using slot.write))
    (changes_copy stores (by simpa using by region))
  have empty := vector_still (empty ()) (changes_copy stores (by simpa using by region))
  replace empty := fun _ : Unit => empty
  have callees := saved.callees
  have room : ∃ k, H.room m (k + sig.length) := by
    obtain ⟨k, all⟩ := site.room
    refine ⟨k, room_fewer (n := lock.length + 2 * sig.length +
      (witness.getLast?.getD []).length) ?_⟩
    unfold inputCost at all
    rwa [show k + sig.length + (lock.length + 2 * sig.length + (witness.getLast?.getD []).length) =
      k + (lock.length + 3 * sig.length + (witness.getLast?.getD []).length) by omega]
  clear stores
  x_heap (leads_walk (H := H) (S := (r 4 - 4392#64, 4392)) host callees cover walk
    (taken := mine) (small := site.sigSmall) (room := room) (more := more)
    (w7 := by simp only [↓readPut]; bv_omega) (w1 := by simp only [↓readPut]; bv_omega)
    (places := by
      constructor <;> first | (simp only [↓readPut]; region) | x_fact)) with
      q out same keeps step
  rw [show r 4 + 18446744073709547224#64 = r 4 - 4392#64 by bv_omega,
    show r 4 + 18446744073709551440#64 = r 4 - 176#64 by bv_omega,
    show r 4 + 18446744073709551480#64 = r 4 - 136#64 by bv_omega,
    show r 4 + 18446744073709551436#64 = r 4 - 180#64 by bv_omega,
    show r 4 + 18446744073709551424#64 = r 4 - 192#64 by bv_omega] at step
  obtain ⟨⟨spent, dataNow, d, e, few, held⟩, token⟩ := step
  simp only [↓readPut] at token
  have now := walk.held.since.owned taken
  have copy : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine keeps_copy keeps (taken_part now (by region)) ?_
    simp only [readRanges, ↓readPut, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨by region, by region, by region, (walk.held.away taken).mono_right (by region),
      by region⟩
  have clear_ : Copy mid out (r 4 - 168#64) (r 4 - 168#64) 24 := by
    refine keeps_copy keeps (taken_part now (by region)) ?_
    simp only [readRanges, ↓readPut, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨by region, by region, by region, (walk.held.away taken).mono_right (by region),
      by region⟩
  have saved := saved.copied host same copy
  have empty := vector_still (empty ()) clear_
  clear copy clear_ keeps
  have some_ : pushOnlyLastData sig [] ≠ none := fun none => by
    rw [isPushOnly_eq_isSome sig [], none] at pushes
    exact absurd pushes (by decide)
  obtain ⟨tk, tail, less, -, -, -, token⟩ := token.resolve_left fun h => some_ h.2
  by_cases push : tk ≤ 0x60
  · rw [ite_eq_left push] at token
    obtain ⟨dataNext, ptrNext, d, e, walk⟩ := token
    obtain ⟨shown, fixed⟩ := sigAt.object.user
    have size := sigAt.object.field walk.held.same 28 4 (by decide)
    have code' := saved.code .countWitnessSigOps
    replace empty := fun _ : Unit => empty
    x_run code' 422
    exact next tail _ _ _ less ⟨⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩,
      by x_fact, by x_fact, saved, empty (), _, _, _, _, walk⟩ (by x_fact) (by x_fact)
  · rw [ite_eq_right push] at token
    exact absurd token some_

/-- The loop goes to the end of the script. -/
theorem inputLoop (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : InputSite p H r flags sig lock x witness m) (pushes : isPushOnly sig = true)
    (place : ScriptPlaced (r 7) s sig.length m) (now : InputWalk p H fs r sig m s rest u heap)
    (u0 : u 0 = readLE heap (r 4 - 176#64) 8) (u6 : u 6 = readLE m (r 7 + 28#64) 4)
    {post : State → Prop} (done : ∀ q g out, InputWalk p H fs r sig m s [] q out →
      Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 442#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64CountWitnessSigOpsBase + 422#64, u, g, heap, fs⟩ post := by
  generalize size : rest.length = n
  induction n using Nat.strong_induction_on generalizing rest u g heap with
  | _ n ih =>
    exact inputTest host site place now u0 u6 (fun _ q g now => done q g heap now)
      fun more q g now u6 => inputRound host cover site pushes more now u6
        fun tail q g out less now q0 q6 => ih tail.length (size ▸ less) now q0 q6 rfl

end BtcLean.Impl.ISA.X86.Chain
