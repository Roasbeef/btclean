import BtcLean.Impl.ISA.X86.GrowNeeds
import BtcLean.Impl.ISA.X86.GrowSliceCode
import BtcLean.Impl.ISA.X86.GrowSliceDefer

/-!
  # The run of bytes.growSlice on x86-64

  Checked claims:
  * Every run returns a new array with the old bytes at its start. The array has
    room for the requested bytes and for twice the old capacity.
-/

namespace BtcLean.Impl.ISA.X86.GrowSlice

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {src : Word} {depth cost cap n c d : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- Every run returns a new array with the old bytes. -/
theorem growSlice_run (enter : GoEnter p H depth 40 here btcdAMD64BufferGrowSlice I start s)
    (needs : BufferGrow.Needs p lib H d I start) (deep : 184 + d ≤ depth)
    (r0 : s.regs 0 = src) (r3 : s.regs 3 = word msg.length) (r1 : s.regs 1 = word cap)
    (r7 : s.regs 7 = word n) (size : c = max (msg.length + n) (2 * cap)) (some : 0 < c)
    (small : c < 2 ^ 60) (price : ∀ k ≤ rounded c, H.charge k ≤ cost)
    (room : cost ≤ H.room s.mem)
    (source : Source p H ⟨s.regs 4, depth, 40⟩ s.mem src msg.length)
    (bytes : Stored src msg s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 3 = word msg.length ∧ ∃ new, t.regs 1 = word new ∧
      c ≤ new ∧ new ≤ rounded c ∧ New p H (t.regs 0) new s.mem t.mem ∧
      Stored (t.regs 0) msg t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] cost s.mem t.mem) s := by
  have code := needs.texts (here, btcdAMD64BufferGrowSlice) (by simp [BufferGrow.texts])
  have user := needs.user
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := 40 + d) (rs := []) enter
    (show 144 + (40 + d) ≤ depth by omega) (by decide)
  have below := source.callee (k := 144) (d := 40 + d) (top := layout.top) enter.frame.held
    (by dsimp only; omega) (by dsimp only; decide)
  refine Served.block (sizes b.kept code user run r0 r3 r1 r7 size (by omega))
    fun u ⟨run, flags, k, u0, u3, u7⟩ => ?_
  refine Served.block (enters k code user (by omega) run flags u0 u3 u7 some (by omega))
    fun u ⟨m, k, at_, u0, args, type⟩ => ?_
  refine k.grow_bytes needs.grows at_ (needs.texts _ (by simp [BufferGrow.texts])) (by omega)
    (by decide) needs.byte u0 args type some (by omega) (fun i le => by
      have := price i le
      omega) (of_decide_eq_true rfl) (by decide) fun t new run k1 t3 t1 le most fresh => ?_
  obtain ⟨o, t0⟩ : ∃ o, t.regs 0 = o := ⟨_, rfl⟩
  rw [t0] at fresh
  have fresh := fresh.before k.effect.grown
  have own := fresh.owned b.kept.frame
  have paid := price new most
  -- The function clears the new array.
  refine Served.block (wipes k1.rebase code user (by omega) run t0 t3 t1)
    fun u ⟨m, k2, at_, u0, u3⟩ => ?_
  have own := own.after k2.effect.grown
  have k2 := k1.join k2
  refine k2.clears needs.clears at_ (needs.texts _ (by simp [BufferGrow.texts])) (by omega)
    (by decide) own fresh.free u0 (by
      rw [u3, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact le) fun t run k3 own => ?_
  -- It copies the old bytes, unless the two arrays start at the same address.
  have fits : msg.length ≤ c := by omega
  refine Served.block (compares k3 code user run fits (by omega))
    fun u ⟨mem, u1, u2, u6, ends⟩ => ?_
  rw [← mem] at k3 own
  have finish {l : Fields} {v : State}
      (k : Kept p H layout (s.regs 4 - word layout.frame) (s.regs 14) (40 + d) I start s.mem
        (l ++ [(144, 8, readLE s.mem (s.regs 4) 8)]) (0 + H.charge new + 0) v.mem)
      (own : GoOwned p H ⟨s.regs 4 - word layout.frame, 40 + d, layout.top⟩ I o new v.mem)
      (run : Runs (here + 278) (s.regs 4 - word layout.frame) (s.regs 14) v)
      (held : Stored o msg v.mem) (v1 : v.regs 1 = o)
      (v2 : v.regs 2 = word msg.length) (v6 : v.regs 6 = word new) :
      Served p lib (fun t => Back s t ∧ t.regs 3 = word msg.length ∧
        ∃ new, t.regs 1 = word new ∧ c ≤ new ∧ new ≤ rounded c ∧
          New p H (t.regs 0) new s.mem t.mem ∧ Stored (t.regs 0) msg t.mem ∧
          GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] cost s.mem t.mem) v := by
    have k := k.forget (l' := [(144, 8, readLE s.mem (s.regs 4) 8)])
      fun _ mem => List.mem_append_right _ mem
    refine Served.block (defers k.rebase code user (by omega) run v1 v2 v6) fun u ⟨m, k5, at_⟩ => ?_
    refine (Defer.defer_run (at_.enter k5.frame (needs.texts _ (by simp [BufferGrow.texts]))
      (d := 32 + d) (by omega) (by omega) (by decide)) (needs.texts _ (by simp [BufferGrow.texts]))
      (needs.texts _ (by simp [BufferGrow.texts])) user needs.recovers le_rfl).bind
      fun t ⟨back, effect⟩ => ?_
    have e := at_.effect (qs := []) k5.frame (by omega) effect fun r mem => nomatch mem
    have k6 := k5.step (rs := []) e (fun q mem => ⟨k5.inside q mem, nofun⟩) nofun
    refine Served.block (leaves k6 code user enter.canonical (at_.back back))
      fun z ⟨run, same, z0, z3, z1⟩ => .done ?_
    rw [← same] at k6
    have ⟨back, effect⟩ := close (b.turn (k.join k6)) run
    have total : New p H o new s.mem z.mem :=
      .of_owned (own.after k6.effect.grown) fresh.free
    have source : Source p H ⟨s.regs 4 - word layout.frame, 40 + d, layout.top⟩ v.mem o
        msg.length := by simpa [word] using (Source.owned own).part 0 msg.length (by omega)
    refine ⟨back, z3, new, z1, le, most, z0 ▸ total, z0 ▸ fun i hi => ?_, ?_⟩
    · exact (k6.same source i hi).trans (held i hi)
    exact (effect.weaken (by omega)).mono fun r mem => ⟨r, by simpa using mem, .refl r⟩
  rcases ends with ⟨same, run⟩ | ⟨-, run, u0⟩
  · -- The new array was free, so the old slice is empty.
    have none : msg.length = 0 := by
      by_contra! some
      have free := fresh.free 0 (by omega)
      rw [← same] at free
      exact free (source.2.1.2 0 (by omega)).live
    exact finish (l := (72, 8, word new) :: (80, 8, word c) :: (120, 8, o) ::
      [(160, 8, word msg.length), (152, 8, src), (56, 8, word c)]) k3 own run
      (fun i hi => absurd hi (by omega)) u1 u2 u6
  refine Served.block (copies k3.rebase code user (by omega) run u0 u1 u2 u6)
    fun v ⟨m, k4, at_, v0, v3, v1⟩ => ?_
  have own := own.after k4.effect.grown
  have k4 := k3.join k4
  have whole : new < 2 ^ 63 := by
    unfold rounded at most
    omega
  refine k4.append needs.copies at_ (needs.texts _ (by simp [BufferGrow.texts])) (by omega)
    (by decide) own fresh.free (out := []) (chunk := msg)
    (fun i hi => absurd hi (Nat.not_lt_zero i))
    (v0.trans (BitVec.add_zero o).symm) v3 v1 (by simpa using fits.trans le) whole
    (k4.source below) (fun i hi => (k4.same below i hi).trans (bytes i hi))
    fun t run k5 own held => ?_
  refine Served.block (copied k5 code user run) fun u ⟨mem, run, u1, u2, u6⟩ => ?_
  rw [← mem] at k5 own held
  exact finish (l := [(48, 8, word msg.length), (112, 8, o), (64, 8, word new)]) k5 own run held
    u1 u2 u6

end BtcLean.Impl.ISA.X86.GrowSlice
