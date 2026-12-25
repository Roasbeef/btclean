import BtcLean.Impl.ISA.X86.PayToHashSwitch

/-!
  # The redeem script in the list of scripts on x86-64

  Checked claims:
  * Step appends the redeem script to the new list. It then asks for the saved
    stack without its top item.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {L : Layout} {l : Fields}
  {sp g vm main data len room old : Word}
  {rs : List (Word × Nat)}
  {depth cost n : Nat} {I : Word → Prop} {start first : Memory} {s : State} {v : View}

/-- A store of the routine into a new object. -/
theorem fresh_store {L : Layout} {l E : Fields} {o x base pc fs : Word}
    {code : Array (BitVec 8)} {r : Nat → Word} {f : Flags} {m : Memory} {post : State → Prop}
    {size : Nat} (user : Canonical p) (b : Stage p H L rs sp g depth I start first l cost m)
    (e : Engine p H ⟨sp, depth, L.top⟩ I m vm main E) (text : Linked p I start (base, code))
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (free : ∀ i, i < size → ¬H.live first (o + word i)) (apart : DisjointRead vm 440 o size)
    (j k : Nat) (fits : j + k ≤ size)
    (run : ∀ q, q = storeLE k m (o + word j) x →
      Stage p H L rs sp g depth I start first l cost q →
      Engine p H ⟨sp, depth, L.top⟩ I q vm main E → GoOwned p H ⟨sp, depth, L.top⟩ I o size q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (o + word j) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (o + word j) x, fs⟩ post := by
  have writes : Changes [(o, size)] m (storeLE k m (o + word j) x) :=
    .store (List.mem_singleton_self _) fits rfl _ _
  have effect := own.own (C := writerAssert) (List.mem_singleton_self _) writes
  have kept := (b.widen (qs := (o, size) :: rs) fun r mem => .tail _ mem).step effect
    (fun q one => by rw [List.mem_singleton.mp one]; exact .head _)
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
  exact ⟨user.write (own.write.field _ _ fits), run _ rfl ⟨kept.kept, b.effect.fresh free writes⟩
    (e.after effect fun q mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact apart.flip.field q.1 q.2.1 (e.inside q mem))
    (own.after effect.grown) (text.now kept.kept.frame)⟩

/-- A store to the engine does not change another object. -/
theorem engine_store {a : StackArea} {E : Fields} {m q : Memory} {o x : Word} {off k size : Nat}
    (e : Engine p H a I m vm main E) (own : GoOwned p H a I o size m)
    (eq : q = storeLE k m (vm + word off) x) (inner : covered off k = true) :
    GoOwned p H a I o size q :=
  own.after ((e.part off k inner).own (C := writerAssert) (List.mem_singleton_self _)
    (eq ▸ .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _
      _)).grown

/-- Step appends the redeem script to the new list and asks for the saved
stack without its top item. -/
theorem append {new : Word} (F : Held L vm l)
    (b : Stage p H L rs sp g depth I start first
      (redeemed data len room l) cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p)
    (tables : Opcodes p I start) (deep : 8 ≤ depth)
    (run : Runs (here + 811) sp g s)
    (r0 : s.regs 0 = new) (r3 : s.regs 3 = 3#64) (r1 : s.regs 1 = 4#64)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I new 96 s.mem)
    (free : ∀ i, i < 96 → ¬H.live first (new + word i)) (apart : DisjointRead vm 440 new 96)
    (saved : v.saved = (old, word (n + 1), word (n + 1))) (small : n + 1 < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H L rs sp g depth I start first l
        cost m ∧
      Engine p H ⟨sp, depth, L.top⟩ I m vm main
        (({ v with list := new, count := 3, limit := 4 } : View).fields main) ∧
      Enters btcdAMD64SetStackBase (here + 997) sp g m u ∧
      (u.regs 0 = vm + 288 ∧ u.regs 3 = old ∧ u.regs 1 = word n) ∧
      SliceAt m (new + 48) data len room ∧
      GoOwned p H ⟨sp, depth, L.top⟩ I new 96 m := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [F.engine (without k)]
  refine ⟨(without k).get user 256 8 F.top, ?_⟩
  have own0 := own
  have e0 := e
  refine e.write user mine b code 144 8 (({ v with limit := 4 } : View).fields main) rfl rfl
    (by decide)
    (fun q => (read_word _ _ q).trans r1) fun m eq b e text => ?_
  have own := engine_store e0 own0 eq (by decide)
  have quiet : readLE m btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  have own0 := own
  have e0 := e
  refine e.write user mine b code 128 8 (({ v with list := new, limit := 4 } : View).fields main)
    rfl rfl
    (by decide) (fun q => (read_word _ _ q).trans r0) fun m eq b e text => ?_
  have own := engine_store e0 own0 eq (by decide)
  have k := b.kept
  go_step text run [F.engine (without k)]
  refine ⟨(without k).get user 256 8 F.top, ?_⟩
  have own0 := own
  have e0 := e
  refine e.write user mine b code 136 8 (({ v with list := new, limit := 4, count := 3 } :
    View).fields
    main) rfl rfl (by decide) (fun q => (read_word _ _ q).trans r3) fun m eq b e text => ?_
  have own := engine_store e0 own0 eq (by decide)
  have k := b.kept
  have at0 : new + ((3#64 + 3#64 <<< 1) <<< 3 + -24) = new + word 48 := congrArg _ (by decide)
  have at1 : new + ((3#64 + 3#64 <<< 1) <<< 3 + -16) = new + word 56 := congrArg _ (by decide)
  have at2 : new + ((3#64 + 3#64 <<< 1) <<< 3 + -8) = new + word 64 := congrArg _ (by decide)
  go_step text run [known% k 80 8 (len), r0, r3, at1]
  refine ⟨k.get user 80 8 (F.reach (by decide)), ?_⟩
  refine fresh_store user b e code own free apart 56 8 (by decide) fun m1 one b e own text => ?_
  have k := b.kept
  go_step text run [known% k 96 8 (room), at2]
  refine ⟨k.get user 96 8 (F.reach (by decide)), ?_⟩
  refine fresh_store user b e code own free apart 64 8 (by decide) fun m2 two b e own text => ?_
  have k := b.kept
  have quiet : readLE m2 btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 200 8 (data), at0]
  refine ⟨k.get user 200 8 (F.reach (by decide)), ?_⟩
  go_step text run [at0]
  refine fresh_store user b e code own free apart 48 8 (by decide) fun m3 three b e own text => ?_
  have table : v.saved.1 = old := by rw [saved]
  have length : v.saved.2.1 = word (n + 1) := by rw [saved]
  have space : v.saved.2.2 = word (n + 1) := by rw [saved]
  have last : word (n + 1) - 1 = word n := by simp only [word]; bv_omega
  go_step text run [(field% e 280 8 (v.saved.2.2)).trans space,
    (field% e 272 8 (v.saved.2.1)).trans length, last]
  refine ⟨e.get user 280 8 (by decide), e.get user 272 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    simp only [word, decide_eq_true_eq, BitVec.toNat_ofNat]
    omega)]
  go_step text run [(field% e 264 8 (v.saved.1)).trans table]
  exact ⟨e.get user 264 8 (by decide), b.kept.below user deep, by dsimp only; decide, _, .refl, _,
    b.forget fun q mem => .tail _ (.tail _ (.tail _ mem)), e,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, ⟨rfl, rfl, rfl⟩,
    Get.header_put (a := new + 48) (by simpa [BitVec.add_assoc] using one)
      (by simpa [BitVec.add_assoc] using two) three, own⟩

end BtcLean.Impl.ISA.X86.PayToHash.Tail
