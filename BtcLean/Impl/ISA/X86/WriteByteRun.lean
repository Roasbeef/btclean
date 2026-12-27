import BtcLean.Impl.ISA.X86.WriteByteCode
import BtcLean.Impl.ISA.X86.WriteRun

/-!
  # The run of the method WriteByte of bytes.Buffer on x86-64

  Checked claims:
  * Every run appends the low byte of its argument to the buffer. It returns no
    error.
-/

namespace BtcLean.Impl.ISA.X86.BufferWriteByte

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Holds)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {o ptr cap v : Word}
  {depth d top fee room : Nat} {I : Word → Prop} {start m : Memory} {s : State} {msg : List UInt8}

/-- The low byte of a word, as an element of the message. -/
abbrev low (v : Word) : UInt8 := UInt8.ofBitVec (v.truncate 8)

/-- The stored byte follows the old ones. -/
theorem append_byte (bytes : Stored ptr msg m) (small : msg.length + 1 < 2 ^ 64) :
    Stored ptr (msg ++ [low v]) (storeLE 1 m (ptr + word msg.length) v) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  have far : (ptr + word i - (ptr + word msg.length)).toNat = (word i - word msg.length).toNat :=
    congrArg BitVec.toNat (by ring)
  have left : (word i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have right : (word msg.length).toNat = msg.length := Nat.mod_eq_of_lt (by omega)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · rw [List.getElem_append_left lt, ← bytes i lt, storeLE, ite_eq_right]
    rw [far, BitVec.toNat_sub, left, right]
    omega
  simp [storeLE, low]

/-- Every run appends one byte. -/
theorem byte_run (enter : GoEnter p H depth 24 here btcdAMD64BufferWriteByte I start s)
    (code : Linked p I start (here, btcdAMD64BufferWriteByte))
    (needs : BufferGrow.Needs p lib H d I start) (deep : 272 + d ≤ depth) (r0 : s.regs 0 = o)
    (held : HeldBuffer p H ⟨s.regs 4, depth, 24⟩ I o ptr cap msg s.mem)
    (most : msg.length + 1 ≤ top) (small : top < 2 ^ 58)
    (price : ∀ k ≤ rounded (2 * top), H.charge k ≤ fee) (room : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 0 = 0 ∧
      Appends p H o ptr cap (msg ++ [low (s.regs 3)]) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(o, 40), (ptr, cap.toNat), (s.regs 4 + 8, 16)] fee
        s.mem t.mem) s := by
  have user := needs.user
  have fits := held.holds.fits
  have wide := held.holds.small
  obtain ⟨sp, base, run, b, close⟩ := Stage.place (L := layout) (d := 248 + d)
    (rs := [(o, 40), (ptr, cap.toNat)]) enter (show 24 + (248 + d) ≤ depth by omega) (by decide)
  have seat : (StackArea.mk (s.regs 4) depth 24).callee 24 (248 + d) layout.top =
      ⟨sp, 248 + d, layout.top⟩ := by rw [← base]; rfl
  have own := held.head.callee (k := 24) (d := 248 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  have data := held.data.callee (k := 24) (d := 248 + d) (top := layout.top) enter.frame
    (by dsimp only; omega) (by dsimp only; decide)
  rw [seat] at own data
  have same : word cap.toNat = cap := by simp [word]
  have b1 : Handles p H layout [(o, 40)] sp (s.regs 14) (248 + d) I start s.mem
      [(24, 8, readLE s.mem (s.regs 4) 8)] 0 o 40
      (BufferGrow.header ptr msg.length cap.toNat) s.mem :=
    { stage := ⟨b.kept, .refl⟩
      own := own
      mine := .head _
      holds := by
        simpa [BufferGrow.header, Holds, word, same] using
          And.intro held.holds.base ⟨held.holds.size, held.holds.room, held.holds.unread⟩
      inside := by simp [BufferGrow.header] }
  refine Served.block (opens b1 code user (by omega) run r0 rfl fits wide) fun u ⟨m, next⟩ => ?_
  have canonical := enter.canonical
  have part : Source p H ⟨sp, 248 + d, layout.top⟩ s.mem ptr msg.length := by
    simpa [word] using (Source.owned data).part 0 msg.length (by omega)
  have away : Clear [(o, 40)] ptr msg.length := .single fun i hi => held.apart i (by omega)
  have old := BufferGrow.stored held
  have size (x : UInt8) : (msg ++ [x]).length = msg.length + 1 := by simp
  rcases next with ⟨fits, run, mem, b2, u0, u3, u1⟩ | ⟨short, b2, at_, u0, u3⟩
  · -- The byte fits behind the old ones.
    rw [← mem] at b2
    have copy : Stored ptr msg u.mem := fun i hi => (b2.stage.same part away i hi).trans (old i hi)
    refine Served.block (ends (b2.widen (qs := [(o, 40), (ptr, cap.toNat)]) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact .head _) code user canonical run u0 u3 u1 fits wide (data.after b2.stage.effect.grown)
      (.tail _ (.head _)) held.apart.flip) fun t ⟨run, b3, mem, t0⟩ => .done ?_
    have ⟨back, effect⟩ := close b3.stage run
    refine ⟨back, t0, ⟨ptr, cap, ?_, .inl ⟨rfl, rfl⟩⟩, effect.weaken (by omega)⟩
    rw [← same]
    rw [← size (low (s.regs 3))] at b3 fits
    exact BufferGrow.header_at b3.holds (mem ▸ append_byte copy (by omega)) fits wide
  -- The method grow replaces the slice.
  have deep' : 8 ≤ 248 + d := by omega
  have frame := b2.stage.kept.frame
  have now := b2.turn (b2.stage.kept.entered at_ deep')
  have inner : HeldBuffer p H ⟨u.regs 4, 240 + d, 24⟩ I o ptr cap msg u.mem :=
    { head := at_.owned frame (by omega) (by decide) b2.own
      data := at_.owned frame (by omega) (by decide) (data.after b2.stage.effect.grown)
      aligned := held.aligned
      apart := held.apart
      nil := held.nil
      holds := by
        rw [← same]
        exact BufferGrow.header_at now.holds
          (fun i hi => (now.stage.same part away i hi).trans (old i hi)) fits wide }
  refine (BufferGrow.grow_run (d := d) (top := top) (fee := fee) (at_.enter frame
    (needs.texts _ (by simp [BufferGrow.texts])) (d := 240 + d) (by omega) (by decide) (by decide))
    needs le_rfl u0 u3 inner short most small price (by
      have := now.stage.effect.grown.room
      omega)).bind fun t ⟨back, t0, ⟨q, new, fresh, fields, fits', wide', copy⟩, effect⟩ => ?_
  have ⟨e, stage⟩ := b2.stage.visit (qs := [(o, 40)]) (n := 16) at_ deep' effect (fun _ m => m)
    (fun q one => by obtain rfl := List.mem_singleton.mp one; exact b2.own)
    (of_decide_eq_true rfl) (by decide)
  have own' := fresh.owned (at_.frame frame deep')
  have total := fresh.before now.stage.effect.grown
  have apart' : DisjointRead q new o 40 := own.miss total.free
  have b3 : Handles p H layout [(o, 40)] sp (s.regs 14) (248 + d) I start t.mem _ 0 o 40 _ t.mem :=
    { stage := ⟨stage.kept, .refl⟩
      own := b2.own.after e.grown
      mine := .head _
      holds := fields
      inside := by simp [BufferGrow.header] }
  refine Served.block (grown b3 code user (at_.back back) t0) fun v ⟨mem, run, v0, v3, v1⟩ => ?_
  rw [← mem] at b3 copy own' stage
  have b3 := b3.forget (l' := [(24, 8, readLE s.mem (s.regs 4) 8)]) (by simp) fun _ m => m
  refine Served.block (ends (b3.widen (qs := [(o, 40), (q, new)]) fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact .head _) code user canonical run v0 v3 v1 fits' wide' own' (.tail _ (.head _)) apart')
    fun z ⟨run, b4, mem, z0⟩ => .done ?_
  have last : Stage p H layout [(o, 40)] sp (s.regs 14) (248 + d) I start s.mem _ _ z.mem :=
    ⟨b4.stage.kept, stage.effect.absorb total.free (b4.stage.effect.mono fun r one =>
      ⟨r, by
        simp only [List.cons_append, List.nil_append, List.mem_cons] at one ⊢
        tauto, .refl r⟩)⟩
  have ⟨back, effect⟩ := close (last.widen (qs := [(o, 40), (ptr, cap.toNat)]) fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact .head _) run
  have final := own'.after b4.stage.effect.grown
  have width : (word new).toNat = new := Nat.mod_eq_of_lt (by omega)
  have byte : low (s.regs 3 &&& 0xff) = low (s.regs 3) :=
    congrArg UInt8.ofBitVec (by generalize s.regs 3 = x; bv_decide)
  refine ⟨back, z0, ⟨q, word new, ?_, .inr ?_⟩, effect.weaken (by omega)⟩
  · rw [← size (low (s.regs 3))] at b4 fits'
    refine BufferGrow.header_at b4.holds ?_ fits' wide'
    rw [mem, ← byte]
    exact append_byte copy (by omega)
  rw [width]
  exact ⟨final.read, final.write, total.free, fun i hi => (final.safe.2 i hi).live⟩

end BtcLean.Impl.ISA.X86.BufferWriteByte
