import BtcLean.Impl.ISA.RV64.GrowRun
import BtcLean.Impl.ISA.RV64.WriteByteCode

/-!
  # The run of the method WriteByte of bytes.Buffer on RV64

  Checked claims:
  * Every run appends one byte to the buffer and returns no error.
-/

namespace BtcLean.Impl.ISA.RV64.BufferWriteByte

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open BtcLean.Impl.ISA.BufferGrow (Grown append_byte header header_at header_inside fields low
  stored)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {o ptr cap : Word}
  {depth d top fee : Nat} {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run appends one byte. -/
theorem byte_run (enter : GoEnter p H depth 24 here btcdRV64BufferWriteByte I start s)
    (code : Linked p I start (here, btcdRV64BufferWriteByte))
    (needs : BufferGrow.Needs p lib H d I start) (deep : 240 + d ≤ depth) (r10 : s.regs 10 = o)
    (held : HeldBuffer p H ⟨s.regs 2, depth, 24⟩ I o ptr cap msg s.mem)
    (most : msg.length + 1 ≤ top) (small : top < 2 ^ 58)
    (price : ∀ k ≤ rounded (2 * top), H.charge k ≤ fee) (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 10 = 0 ∧
      Appends p H o ptr cap (msg ++ [low (s.regs 11)]) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(o, 40), (ptr, cap.toNat), (s.regs 2 + 8, 16)] fee
        s.mem t.mem) s := by
  have fits := held.holds.fits
  have wide := held.holds.small
  obtain ⟨sp, base, run, b, close⟩ := Stage.place (L := layout) (d := 216 + d)
    (rs := [(o, 40), (ptr, cap.toNat)]) enter (show 24 + (216 + d) ≤ depth by omega) (by decide)
  have seat : (StackArea.mk (s.regs 2) depth 24).callee 24 (216 + d) layout.top =
      ⟨sp, 216 + d, layout.top⟩ := by rw [← base]; rfl
  have own := held.head.callee (k := 24) (d := 216 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have data := held.data.callee (k := 24) (d := 216 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  rw [seat] at own data
  have same : word cap.toNat = cap := by simp [word]
  have b1 : Handles p H layout [(o, 40)] sp (s.regs 27) (216 + d) I start s.mem [] 0 o 40
      (header ptr msg.length cap.toNat) s.mem :=
    { stage := ⟨b.kept, .refl⟩
      own := own
      mine := .head _
      lined := held.aligned
      holds := fields held
      inside := header_inside }
  have all (r : Word × Nat) : ∀ q ∈ [(o, 40)], q ∈ [(o, 40), r] := fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact .head _
  refine Served.block (opens b1 code run rfl r10 rfl fits wide) fun u next => ?_
  have part : Source p H ⟨sp, 216 + d, layout.top⟩ s.mem ptr msg.length := by
    simpa [word] using (Source.owned data).part 0 msg.length (by omega)
  have away : Clear [(o, 40)] ptr msg.length := .single fun i hi => held.apart i (by omega)
  have old := stored held
  have size (x : UInt8) : (msg ++ [x]).length = msg.length + 1 := by simp
  rcases next with ⟨fits, run, b2, u10, u11, u5⟩ | ⟨short, b2, at_, u10, u11⟩
  · -- The byte fits behind the old ones.
    have copy : Stored ptr msg u.mem := fun i hi => (b2.stage.same part away i hi).trans (old i hi)
    refine Served.block (ends (b2.widen (all _)) code enter.even run u10 u11 u5 fits wide
      (data.after b2.stage.effect.grown) (.tail _ (.head _)) held.apart.flip)
      fun t ⟨run, b3, mem, t10⟩ => .done ?_
    have ⟨back, effect⟩ := close b3.stage run
    refine ⟨back, t10, ⟨ptr, cap, ?_, .inl ⟨rfl, rfl⟩⟩, effect.weaken (by omega)⟩
    rw [← same]
    rw [← size (low (s.regs 11))] at b3 fits
    exact header_at b3.holds (mem ▸ append_byte copy (by omega)) fits wide
  -- The method grow replaces the slice.
  have frame := b2.stage.kept.frame
  have paid := b2.stage.effect.grown.room
  have inner : HeldBuffer p H ⟨sp, 216 + d, 24⟩ I o ptr cap msg u.mem :=
    { head := b2.own.enter frame le_rfl (by dsimp only; decide)
      data := (data.after b2.stage.effect.grown).enter frame le_rfl (by dsimp only; decide)
      aligned := held.aligned
      apart := held.apart
      nil := held.nil
      holds := by
        rw [← same]
        exact header_at b2.holds
          (fun i hi => (b2.stage.same part away i hi).trans (old i hi)) fits wide }
  refine (BufferGrow.grow_run (d := d) (top := top) (fee := fee) (at_.enter frame
    (needs.texts _ (by simp [BufferGrow.texts])) (d := 216 + d) (by omega) (by decide) (by decide))
    needs le_rfl u10 u11 (by rw [at_.run.stack]; exact inner) short most small price (by
      omega)).bind fun t ⟨back, t10, ⟨q, new, fresh, fields, fits', wide', copy⟩, effect⟩ => ?_
  have e := at_.seen (qs := [(o, 40)]) effect
  have stage := b2.stage.change e (fun _ m => m)
    (fun q one => by obtain rfl := List.mem_singleton.mp one; exact b2.own)
    (of_decide_eq_true rfl) (by decide)
  have own' := fresh.owned frame
  have total := fresh.before b2.stage.effect.grown
  have apart' : DisjointRead q new o 40 := own.miss total.free
  have b3 : Handles p H layout [(o, 40)] sp (s.regs 27) (216 + d) I start t.mem _ 0 o 40 _ t.mem :=
    { stage := ⟨stage.kept, .refl⟩
      own := b2.own.after e.grown
      mine := .head _
      lined := held.aligned
      holds := fields
      inside := header_inside }
  refine Served.block (grown b3 code (at_.back back) t10) fun v ⟨mem, run, v10, v11, v5⟩ => ?_
  rw [← mem] at b3 copy own' stage
  have b3 := b3.forget (l' := [(0, 8, s.regs 1)]) (by simp) fun _ m => m
  refine Served.block (ends (b3.widen (all (q, new))) code enter.even run v10 v11 v5 fits' wide'
    own' (.tail _ (.head _)) apart') fun z ⟨run, b4, mem, z10⟩ => .done ?_
  have last : Stage p H layout [(o, 40)] sp (s.regs 27) (216 + d) I start s.mem _ _ z.mem :=
    ⟨b4.stage.kept, stage.effect.absorb total.free (b4.stage.effect.mono fun r one =>
      ⟨r, by
        simp only [List.cons_append, List.nil_append, List.mem_cons] at one ⊢
        tauto, .refl r⟩)⟩
  have ⟨back, effect⟩ := close (last.widen (all (ptr, cap.toNat))) run
  have final := own'.after b4.stage.effect.grown
  have width : (word new).toNat = new := Nat.mod_eq_of_lt (by omega)
  have byte : low (s.regs 11 &&& 0xff) = low (s.regs 11) :=
    congrArg UInt8.ofBitVec (by generalize s.regs 11 = x; bv_decide)
  refine ⟨back, z10, ⟨q, word new, ?_, .inr ?_⟩, effect.weaken (by omega)⟩
  · rw [← size (low (s.regs 11))] at b4 fits'
    refine header_at b4.holds ?_ fits' wide'
    rw [mem, ← byte]
    exact append_byte copy (by omega)
  rw [width]
  exact ⟨final.read, final.write, total.free, fun i hi => (final.safe.2 i hi).live⟩

end BtcLean.Impl.ISA.RV64.BufferWriteByte
