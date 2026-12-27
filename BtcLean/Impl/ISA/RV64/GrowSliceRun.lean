import BtcLean.Impl.ISA.RV64.GrowNeeds
import BtcLean.Impl.ISA.RV64.GrowSliceCode
import BtcLean.Impl.ISA.RV64.GrowSliceDefer

/-!
  # The run of bytes.growSlice on RV64

  Checked claims:
  * Every run returns a new array with the old bytes at its start. The array has
    room for the requested bytes and for twice the old capacity.
-/

namespace BtcLean.Impl.ISA.RV64.GrowSlice

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Method (Runs)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

variable {p : Permissions} {lib : Library} {H : GoHeap} {src : Word} {depth cost cap n c d : Nat}
  {I : Word → Prop} {start : Memory} {s : State} {msg : List UInt8}

/-- The code of one entry of the list. -/
macro (name := growText) "grow_text% " needs:ident : term =>
  `(BufferGrow.Needs.texts $needs _ (by simp [BufferGrow.texts]))

/-- Every run returns a new array with the old bytes. -/
theorem growSlice_run (enter : GoEnter p H depth 40 here btcdRV64BufferGrowSlice I start s)
    (needs : BufferGrow.Needs p lib H d I start) (deep : 168 + d ≤ depth)
    (r10 : s.regs 10 = src) (r11 : s.regs 11 = word msg.length) (r12 : s.regs 12 = word cap)
    (r13 : s.regs 13 = word n) (size : c = max (msg.length + n) (2 * cap)) (some : 0 < c)
    (small : c < 2 ^ 60) (price : ∀ k ≤ rounded c, H.charge k ≤ cost)
    (room : cost ≤ H.room s.mem)
    (source : Source p H ⟨s.regs 2, depth, 40⟩ s.mem src msg.length)
    (bytes : Stored src msg s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 11 = word msg.length ∧ ∃ new, t.regs 12 = word new ∧
      c ≤ new ∧ new ≤ rounded c ∧ New p H (t.regs 10) new s.mem t.mem ∧
      Stored (t.regs 10) msg t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 32)] cost s.mem t.mem) s := by
  have code : Linked p I start (here, btcdRV64BufferGrowSlice) := grow_text% needs
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := 24 + d) (rs := []) enter
    (show 144 + (24 + d) ≤ depth by omega) (by decide)
  have frame := b.kept.frame
  have below := source.callee (k := 144) (d := 24 + d) (top := layout.top) enter.frame.held
    (by dsimp only; omega) (by dsimp only; decide)
  refine Served.block (sizes b code run rfl r10 r11 r12 r13 size (by omega))
    fun u ⟨run, b, u10, u11, u6⟩ => ?_
  refine Served.block (enters b code run u10 u11 u6 some (by omega))
    fun u ⟨b, at_, u10, args, type⟩ => ?_
  refine b.grow_bytes needs.grows at_ (grow_text% needs) (by omega) (by decide) needs.byte u10 args
    type some (by omega) (fun i le => by
      have := price i le
      omega) (of_decide_eq_true rfl) (by decide) fun t new run b t11 t12 le most fresh => ?_
  obtain ⟨o, t10⟩ : ∃ o, t.regs 10 = o := ⟨_, rfl⟩
  rw [t10] at fresh
  have own := fresh.owned frame
  have paid := price new most
  -- The function clears the new array.
  refine Served.block (wipes b.rebase code run t10 t11 t12) fun u ⟨c1, at_, u10, u11⟩ => ?_
  have own := own.after c1.effect.grown
  have b := b.join c1
  refine b.clears needs.clears at_ (grow_text% needs) (by decide) own fresh.free u10 (by
    rw [u11, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact le) fun t run b own => ?_
  -- It copies the old bytes, unless the two arrays start at the same address.
  have fits : msg.length ≤ c := by omega
  refine Served.block (compares b code run fits (by omega))
    fun u ⟨mem, u5, u11, u7, ends⟩ => ?_
  rw [← mem] at b own
  have finish {l : Fields} {v : State}
      (b : Stage p H layout [] (s.regs 2 - word layout.frame) (s.regs 27) (24 + d) I start s.mem
        (l ++ [(0, 8, s.regs 1)]) (0 + H.charge new + 0) v.mem)
      (own : GoOwned p H ⟨s.regs 2 - word layout.frame, 24 + d, layout.top⟩ I o new v.mem)
      (run : Runs (here + 194) (s.regs 2 - word layout.frame) (s.regs 27) v)
      (held : Stored o msg v.mem) (v5 : v.regs 5 = o)
      (v11 : v.regs 11 = word msg.length) (v7 : v.regs 7 = word new) :
      Served p lib (fun t => Back s t ∧ t.regs 11 = word msg.length ∧
        ∃ new, t.regs 12 = word new ∧ c ≤ new ∧ new ≤ rounded c ∧
          New p H (t.regs 10) new s.mem t.mem ∧ Stored (t.regs 10) msg t.mem ∧
          GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 32)] cost s.mem t.mem) v := by
    have b := b.forget (l' := [(0, 8, s.regs 1)]) fun _ mem => List.mem_append_right _ mem
    refine Served.block (defers b.rebase code run v5 v11 v7) fun u ⟨c1, at_⟩ => ?_
    refine (Defer.defer_run (at_.enter c1.kept.frame (grow_text% needs) (d := 24 + d) (by omega)
      (by decide) (by decide)) (grow_text% needs) (grow_text% needs) needs.recovers le_rfl).bind
      fun t ⟨back, effect⟩ => ?_
    rw [at_.run.stack] at effect
    have c1 := c1.step effect nofun nofun
    refine Served.block (leaves c1 code enter.even (at_.back back))
      fun z ⟨run, same, z10, z11, z12⟩ => .done ?_
    rw [← same] at c1
    have ⟨back, effect⟩ := close (b.join c1) run
    have total : New p H o new s.mem z.mem := .of_owned (own.after c1.effect.grown) fresh.free
    have source : Source p H ⟨s.regs 2 - word layout.frame, 24 + d, layout.top⟩ v.mem o
        msg.length := by simpa [word] using (Source.owned own).part 0 msg.length (by omega)
    exact ⟨back, z11, new, z12, le, most, z10 ▸ total, z10 ▸ fun i hi =>
      (c1.same source nofun i hi).trans (held i hi), effect.weaken (by omega)⟩
  rcases ends with ⟨same, run⟩ | ⟨-, run, u10⟩
  · -- The new array was free, so the old slice is empty.
    have none : msg.length = 0 := by
      by_contra! some
      have free := fresh.free 0 (by omega)
      rw [← same] at free
      exact free (source.2.1.2 0 (by omega)).live
    exact finish (l := (80, 8, word new) :: (88, 8, word c) :: (128, 8, o) ::
      [(160, 8, word msg.length), (152, 8, src), (64, 8, word c)]) b own run
      (fun i hi => absurd hi (by omega)) u5 u11 u7
  refine Served.block (copies b.rebase code run u10 u5 u11 u7)
    fun v ⟨c1, at_, v10, v11, v12⟩ => ?_
  have own := own.after c1.effect.grown
  have b := b.join c1
  have whole : new < 2 ^ 63 := by
    unfold rounded at most
    omega
  refine b.copy needs.moves at_ (grow_text% needs) (by decide) own fresh.free v10 v11 v12
    (fits.trans le) whole (b.source below)
    (fun i hi => (b.same below nofun i hi).trans (bytes i hi)) fun t run b own held => ?_
  refine Served.block (copied b code run) fun u ⟨mem, run, u5, u11, u7⟩ => ?_
  rw [← mem] at b own held
  exact finish (l := [(56, 8, word msg.length), (120, 8, o), (72, 8, word new)]) b own run held
    u5 u11 u7

end BtcLean.Impl.ISA.RV64.GrowSlice
