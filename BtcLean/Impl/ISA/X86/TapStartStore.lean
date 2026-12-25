import BtcLean.Impl.ISA.TapData
import BtcLean.Impl.ISA.X86.GoPairs
import BtcLean.Impl.ISA.X86.PayToHashAppend
import BtcLean.Impl.ISA.X86.TreePathCommit
import BtcLean.Impl.ISA.X86.WitnessStartCode

/-!
  # verifyWitnessProgram stores the leaf hash of a tapscript on x86-64

  Checked claims:
  * `leaves`: the function copies the leaf hash from the result area of the
    call to the Taproot data of the engine. Then it asks for a longer list of
    scripts, because the list has two scripts and no more room.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (TapData leafStored leafStored_words)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine movedWords)
open BtcLean.Impl.ISA.X86.WitnessTree (entered leafed)

set_option maxRecDepth 32768

/-- The words of the engine for a program of version one. The Taproot data is at `o`. -/
abbrev Setup.tapFields (v : Setup) (main o : Word) : Fields :=
  [(80, 2, 0), (128, 8, v.list), (136, 8, word v.count), (144, 8, word v.limit),
    (152, 8, word v.index), (160, 8, 0), (288, 8, main), (296, 8, word v.items),
    (304, 8, word 1003), (328, 8, 0), (376, 8, 0), (384, 8, 1), (392, 8, v.data),
    (400, 8, word v.size), (408, 8, v.room), (424, 8, o)]

variable {p : Permissions} {H : GoHeap}
  {sp g link vm main wit cap data room o x budget a b c : Word}
  {rs : List (Word × Nat)} {depth cost k len : Nat} {I : Word → Prop} {start first : Memory}
  {s : State} {v : Setup}

/-- Changes of the routine in a new object. -/
theorem fresh_change {L : Layout} {l E : Fields} {m q : Memory} {size : Nat}
    (b : Stage p H L rs sp g depth I start first l cost m)
    (e : Engine p H ⟨sp, depth, L.top⟩ I m vm main E)
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (free : ∀ i, i < size → ¬H.live first (o + word i)) (apart : DisjointRead vm 440 o size)
    (writes : Changes [(o, size)] m q) :
    Stage p H L rs sp g depth I start first l cost q ∧
      Engine p H ⟨sp, depth, L.top⟩ I q vm main E ∧
      GoOwned p H ⟨sp, depth, L.top⟩ I o size q := by
  have effect := own.own (C := writerAssert) (List.mem_singleton_self _) writes
  have kept := (b.widen (qs := (o, size) :: rs) fun r mem => .tail _ mem).step effect
    (fun q one => by rw [List.mem_singleton.mp one]; exact .head _)
    fun q one => by obtain rfl := List.mem_singleton.mp one; exact own
  exact ⟨⟨kept.kept, b.effect.fresh free writes⟩, e.after effect fun q mem r one => by
    obtain rfl := List.mem_singleton.mp one
    exact apart.flip.field q.1 q.2.1 (e.inside q mem), own.after effect.grown⟩

/-- Two stores of the routine into a new object, one after the other. -/
theorem fresh_pair {L : Layout} {l E : Fields} {y base pc fs : Word} {code : Array (BitVec 8)}
    {r : Nat → Word} {f : Flags} {m : Memory} {post : State → Prop} {size : Nat}
    (user : Canonical p) (b : Stage p H L rs sp g depth I start first l cost m)
    (e : Engine p H ⟨sp, depth, L.top⟩ I m vm main E) (text : Linked p I start (base, code))
    (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (free : ∀ i, i < size → ¬H.live first (o + word i)) (apart : DisjointRead vm 440 o size)
    (j j' : Nat) (next : j' = j + 8) (fits : j + 16 ≤ size)
    (run : ∀ q, q = storeLE 8 (storeLE 8 m (o + word j) x) (o + word j') y →
      Stage p H L rs sp g depth I start first l cost q →
      Engine p H ⟨sp, depth, L.top⟩ I q vm main E → GoOwned p H ⟨sp, depth, L.top⟩ I o size q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (o + word j) 16 ∧ CheckedArrives p ⟨pc, r, f,
      storeLE 8 (storeLE 8 m (o + word j) x) (o + word j') y, fs⟩ post := by
  subst next
  have ⟨b, e, own'⟩ := fresh_change b e own free apart
    (q := storeLE 8 (storeLE 8 m (o + word j) x) (o + word (j + 8)) y)
    ((Changes.store (List.mem_singleton_self _) (by omega) rfl _ _).trans
      (.store (List.mem_singleton_self _) (by omega) rfl _ _))
  exact ⟨user.write (own.write.field _ _ fits), run _ rfl b e own' (text.now b.kept.frame)⟩

/-- The function stores the leaf hash and asks for a longer list. -/
theorem leaves
    (b' : Stage p H layout rs sp g depth I start first
      (leafed data (word len) room k (entered link vm wit cap)) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.tapFields main o))
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I o 72 s.mem)
    (free : ∀ i, i < 72 → ¬H.live first (o + word i)) (apart : DisjointRead vm 440 o 72)
    (made : TapData s.mem o budget a b c)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 3472) sp g s) (full : v.limit = 2)
    (two : v.count = 2) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H layout rs sp g depth I start first
        (leafed data (word len) room k (entered link vm wit cap)) cost m ∧
      Engine p H ⟨sp, depth, layout.top⟩ I m vm main (v.tapFields main o) ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I o 72 m ∧ TapData m o budget a b c ∧
      (∀ i < 32, m (o + 28 + word i) = s.mem (sp + word i)) ∧
      Enters btcdAMD64GrowSliceBase (here + word 3590) sp g m u ∧ u.regs 0 = v.list ∧
      (u.regs 3 = word 3 ∧ u.regs 1 = word 2 ∧ u.regs 7 = 1) ∧
      u.regs 6 = GoElement.bytes.base := by
  have ex := code.1
  have h0 := b'.kept
  have text := code.now h0.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have h := (((h0.peek 24 (by decide)).peek 16 (by decide)).peek 8 (by decide)).peek 0 (by decide)
  generalize w0 : readLE s.mem (sp + word 0) 8 = x0 at h
  generalize w1 : readLE s.mem (sp + word 8) 8 = x1 at h
  generalize w2 : readLE s.mem (sp + word 16) 8 = x2 at h
  generalize w3 : readLE s.mem (sp + word 24) 8 = x3 at h
  have at0 : sp + word 0 = sp := BitVec.add_zero sp
  go_step text run [(congrArg (readLE s.mem · 8) at0).symm.trans (known% h 0 8 x0),
    known% h 8 8 x1]
  refine ⟨(congrArg (UserSpan p.readable · 16) at0).mp (h.get user 0 16 (by decide)), ?_⟩
  refine Kept.pair user h code 296 304 rfl (of_decide_eq_true rfl) (by decide) fun m1 h text => ?_
  go_step text run [known% h 16 8 x2, show readLE m1 (sp + 24#64) 8 = x3 from known% h 24 8 x3]
  refine ⟨h.get user 16 16 (by decide), ?_⟩
  refine Kept.pair user h code 312 320 rfl (of_decide_eq_true rfl) (by decide) fun m2 h text => ?_
  have e2 := e.kept h
  have own2 := own.after h.effect.grown
  have b2 := b'.turn h
  go_step text run [known% h 392 8 vm, field% e2 424 8 o]
  refine ⟨h.get user 392 8 (by decide), e2.get user 424 8 (by decide), ?_⟩
  refine ⟨?_, h.get user 296 16 (by decide), ?_⟩
  · have := (user.read own.read).field 0 1 (by decide)
    rwa [show o + BitVec.ofNat 64 0 = o from BitVec.add_zero o] at this
  refine fresh_pair user b2 e2 code own2 free apart 28 36 rfl (by decide)
    fun m3 eq3 b3 e3 own3 text => ?_
  have k3 := b3.kept
  go_step text run []
  refine ⟨k3.get user 312 16 (by decide), ?_⟩
  refine fresh_pair user b3 e3 code own3 free apart 44 52 rfl (by decide)
    fun m4 eq4 b4 e4 own4 text => ?_
  have k4 := b4.kept
  go_step text run [field% e4 144 8 (word v.limit), field% e4 136 8 (word v.count),
    field% e4 128 8 (v.list), full, two]
  refine ⟨e4.get user 144 8 (by decide), e4.get user 136 8 (by decide),
    e4.get user 128 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  have y0 : readLE m2 (sp + 296) 8 = x0 := known% h 296 8 x0
  have y1 : readLE m2 (sp + 304) 8 = x1 := known% h 304 8 x1
  have y2 : readLE m3 (sp + 312) 8 = x2 := known% k3 312 8 x2
  have y3 : readLE m3 (sp + 320) 8 = x3 := known% k3 320 8 x3
  have same : m4 = leafStored m2 o fun i => match i with
      | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3 := by
    rw [eq4, show readLE m3 (sp + 312#64) 8 = x2 from y2,
      show readLE m3 (sp + 320#64) 8 = x3 from y3, eq3, y0,
      show readLE m2 (sp + 304#64) 8 = x1 from y1]
    rfl
  have hash : ∀ i < 32, m4 (o + 28 + word i) = s.mem (sp + word i) :=
    words_copied (n := 4) fun i lt => by
      rw [same, leafStored_words _ i lt]
      interval_cases i
      · exact w0.symm
      · exact w1.symm
      · exact w2.symm
      · exact w3.symm
  refine ⟨k4.below user deep, by dsimp only; decide, _, .refl, m4,
    b4.forget fun q mem => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ mem))))))), e4, own4, ?_,
    fun i lt => (congrArg m4 (BitVec.add_assoc _ _ _).symm).trans (hash i lt),
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl,
    ⟨(by decide : word 2 + 1 = word 3), rfl, rfl⟩, (by decide : here + 2319040#64 = _)⟩
  rw [same]
  exact (made.kept fun i n fits => h.effect.read (own.safe.field i n fits) fun r one =>
    (h.clear (.owned own) r one).field i n fits).leaf _

end BtcLean.Impl.ISA.X86.WitnessStart
