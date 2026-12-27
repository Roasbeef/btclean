import BtcLean.Impl.ISA.X86.Chain.RedeemSigOps.Loop
import BtcLean.Impl.ISA.X86.Chain.TokenWalk.Call

/-!
# The walk in Core's count for a redeem script on x86-64

Checked claims:

* `redeemRound`: one round reads a push and leaves fewer bytes, or it finds that
  the script has something other than pushes.
* `redeemLoop`: the loop reaches the end of the script, or finds that.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector ScriptPlaced changes_copy changes_frozen keeps_copy
  room_fewer taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r u : Nat → Word} {g : Flags} {lock sig rest : List UInt8} {m heap : Memory}

/-- The script of the input is not a sequence of pushes. -/
def RedeemFailed (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (sig : List UInt8) (m : Memory) : State → Prop :=
  Reached (coreAMD64RedeemSigOpCountBase + 352#64) fs fun u heap =>
    u 4 = r 4 - 120#64 ∧ Forward u ∧ Keeps [13, 14, 15] u r ∧ ItemFrame p fs r m heap ∧
      pushOnlyLastData sig [] = none ∧ ∃ spent data b c, spent ≤ sig.length ∧
        HeldVector (user p) H (r 4 - 4328#64, 4328) (r 4 - 104#64) m spent data b c heap

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem redeemRound (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : RedeemSite p H r lock sig m) (more : rest ≠ [])
    (now : RedeemWalk p H fs r sig m s rest u heap) (u6 : u 6 = s + BitVec.ofNat 64 sig.length)
    {post : State → Prop} (failed : ∀ t, RedeemFailed p H fs r sig m t → Leads p lib t post)
    (next : ∀ tail q g out, tail.length < rest.length → RedeemWalk p H fs r sig m s tail q out →
      q 0 = readLE out (r 4 - 112#64) 8 → q 6 = readLE m (r 6 + 28#64) 4 →
      Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 152#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 104#64, u, g, heap, fs⟩ post := by
  obtain ⟨⟨u4, u3, u5, df, kept⟩, frame, data, ptr, b, c, walk⟩ := now
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨link, _, stack, top, taken, lockAt, sigAt, small, room⟩ := site
  have code' := frame.code .redeemSigOpCount
  have callees := frame.callees
  x_run code' 125
  refine leads_pause (known := fun mid => Changes [(r 4 - 128#64, 8)] heap mid ∧
    readLE mid (r 4 - 128#64) 8 = 8614429#64) ⟨by region, by x_fact⟩ ?_
  rintro mid ⟨stores, ret⟩
  have more' : Part (r 4 - 4328#64, 4328) (r 4 - 4328#64, 4336) := .head (by decide)
  have mine := taken_part taken more'
  have slot : Owned (reads p) (writes p) 8 (r 4 - 128#64, 8) := by region
  have walk := walk_after walk stores (by region) slot.write mine (by region) (by region)
    (by region)
  have frame := frame.copied host (changes_frozen (p := user p) stores (by simpa using slot.write))
    (changes_copy stores (by simpa using by region))
  have callees := frame.callees
  have room' : ∃ k, H.room m (k + sig.length) := by
    obtain ⟨k, all⟩ := room
    refine ⟨k, room_fewer (n := sig.length) ?_⟩
    rwa [Nat.add_assoc, ← Nat.two_mul]
  clear stores
  x_heap (leads_walk (H := H) (S := (r 4 - 4328#64, 4328)) host callees cover walk
    (taken := mine) (small := small) (room := room') (more := more)
    (w7 := by simp only [↓readPut]; bv_omega) (w1 := by simp only [↓readPut]; bv_omega)
    (places := by
      constructor <;> first | (simp only [↓readPut]; region) | x_fact)) with
      q out same keeps step
  rw [show r 4 + 18446744073709547288#64 = r 4 - 4328#64 by bv_omega,
    show r 4 + 18446744073709551504#64 = r 4 - 112#64 by bv_omega,
    show r 4 + 18446744073709551512#64 = r 4 - 104#64 by bv_omega,
    show r 4 + 18446744073709551500#64 = r 4 - 116#64 by bv_omega,
    show r 4 + 18446744073709551488#64 = r 4 - 128#64 by bv_omega] at step
  obtain ⟨⟨spent, dataNow, d, e, few, held⟩, token⟩ := step
  simp only [↓readPut] at token
  have copy : Copy mid out (r 4 - 32#64) (r 4 - 32#64) 40 := by
    refine keeps_copy keeps (taken_part (walk.held.since.owned taken) (by region)) ?_
    simp only [readRanges, ↓readPut, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨by region, by region, by region, (walk.held.away taken).mono_right (by region),
      by region⟩
  have frame := frame.copied host same copy
  clear copy keeps
  have failed (q' : Nat → Word) (g : Flags) (q4 : q' 4 = r 4 - 120#64) (df : Forward q')
      (rest' : Keeps [13, 14, 15] q' r) (none : pushOnlyLastData sig [] = none) :
      Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 352#64, q', g, out, fs⟩ post :=
    failed _ ⟨rfl, rfl, q4, df, rest', frame, none, spent, dataNow, d, e, few, held⟩
  have code' := frame.code .redeemSigOpCount
  rcases token with ⟨zero, none⟩ | ⟨tk, tail, less, one, opcode, byte, next'⟩
  · x_run code' 352
    exact failed _ _ (by x_fact) (by x_fact) (by x_keeps) none
  · obtain ⟨shown, fixed⟩ := sigAt.object.user
    have size := sigAt.object.field held.same 28 4 (by decide)
    x_run code' 152 352
    x_run code' 152 352
    rw [narrow_ofNat, toInt_small32 (by omega)]
    refine leads_branch (fun large => ?_) fun push => ?_
    · rw [ite_eq_right (by omega)] at next'
      exact failed _ _ (by x_fact) (by x_fact) (by x_keeps) next'
    rw [ite_eq_left (by omega)] at next'
    obtain ⟨dataNext, ptrNext, d, e, walk⟩ := next'
    x_run code' 152
    exact next tail _ _ _ less ⟨⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_keeps⟩, frame,
      _, _, _, _, walk⟩ (by x_fact) (by x_fact)

/-- The loop goes to the end of the script or to a token that is not a push. -/
theorem redeemLoop (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : RedeemSite p H r lock sig m) (place : ScriptPlaced (r 6) s sig.length m)
    (now : RedeemWalk p H fs r sig m s rest u heap)
    (u0 : u 0 = readLE heap (r 4 - 112#64) 8) (u6 : u 6 = readLE m (r 6 + 28#64) 4)
    {post : State → Prop} (failed : ∀ t, RedeemFailed p H fs r sig m t → Leads p lib t post)
    (done : ∀ q g out, RedeemWalk p H fs r sig m s [] q out →
      Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 171#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64RedeemSigOpCountBase + 152#64, u, g, heap, fs⟩ post := by
  generalize size : rest.length = n
  induction n using Nat.strong_induction_on generalizing rest u g heap with
  | _ n ih =>
    exact redeemTest host site place now u0 u6 (fun _ q g now => done q g heap now)
      fun more q g now u6 => redeemRound host cover site more now u6 failed
        fun tail q g out less now q0 q6 => ih tail.length (size ▸ less) now q0 q6 rfl

end BtcLean.Impl.ISA.X86.Chain
