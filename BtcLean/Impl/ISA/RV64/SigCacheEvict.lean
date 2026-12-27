import BtcLean.Impl.ISA.RV64.SigCacheAdd
import BtcLean.Impl.ISA.RV64.SigCacheFetch
import BtcLean.Impl.ISA.RV64.SigCacheKeyLoop

/-!
  # The method Add of btcd's signature cache on RV64, up to the assignment

  In a full map Add copies the first key of the iteration to its frame and
  deletes it. After that it builds the new entry and asks for its place in the
  map.

  Checked claims:
  * Each block of the method reaches the next call.
  * At the assignment the frame holds the hash and the entry from the
    arguments.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Runs from_pc)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Add

variable {p : Permissions} {H : GoHeap} {sp g link sc M c cn cc k kn kc e : Word}
  {depth cost : Nat} {I : Word → Prop} {start first : Memory} {l : Fields} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- A byte outside the frame lies outside the copy of the key. -/
private theorem spared {x : Word} (far : held ≤ (x - sp).toNat) :
    32 ≤ (x - (sp + word 39)).toNat := by
  change 344 ≤ _ at far
  rw [sub_add_eq_sub_sub, BitVec.toNat_sub]
  have bound := (x - sp).isLt
  simp only [word, BitVec.toNat_ofNat]
  omega

/-- After the iteration the method copies the key at `e` to its frame and calls
the deletion. It has nothing to delete if the address is nil. -/
theorem evict (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 206) sp g s)
    (known : (288, 8, sc) ∈ l) (avoid : Segwit.Avoid l [(39, 32)] layout.top)
    (first_ : readLE s.mem (sp + 120) 8 = e)
    (key : e ≠ 0 → Span p.readable e 32 ∧ ∀ i, i < 32 → held ≤ (e + word i - sp).toNat)
    (cache : CacheObject p H I start sc M) (jump : Linked p I start deleteJump) :
    CheckedArrives p s fun u => On l cost u.mem ∧ (Runs (here + 316) sp g u ∨
      Enters btcdRV64MapDeleteBase (here + 316) sp g u.mem u ∧ u.regs 10 = mapType ∧
        u.regs 11 = M ∧ u.regs 12 = sp + 39) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [first_]
  refine ⟨b.kept.frame.load (off := 120) (show 120 + 8 ≤ 344 by decide) rfl, ?_⟩
  split_ifs with nil
  · exact ⟨_, .refl, b, .inl ⟨rfl, run.stack, run.thread⟩⟩
  obtain ⟨read, far⟩ := key (by simpa using nil)
  refine from_pc (a := here + 212#64) rfl ?_
  rv_step text 222 run [first_]
  have loop := code.part (sub := ByteLoop.fromKey) 222 (by decide) (by decide) (by decide +kernel)
  refine CheckedArrives.next (b.loop (off := 39) (src := e) loop (ByteLoop.roundKey loop.1) rfl
    rfl rfl run.stack run.thread read (fun i hi => spared (far i hi)) avoid
    (.inl (by decide))) fun u ⟨run, _, b'⟩ => ?_
  replace b' := b'.forget (l' := l) fun q mem => List.mem_append_right _ mem
  have text := code.now b'.kept.frame
  have map := cache.mapNow b'.kept.frame
  dsimp only at text b'
  refine from_pc (a := here + 294#64) (run.pc.trans (by decide)) ?_
  have v0 : readLE u.mem (sp + 288) 8 = sc := b'.kept.holds (288, 8, sc) known
  rv_step text run [v0, map]
  refine ⟨b'.kept.load 288 (by decide) rfl, cache.may 0 (by decide) rfl, ?_⟩
  refine from_pc (a := deleteJump.1) (by dsimp only; decide) ?_
  refine delete_stub.hop jump b'.kept.frame fun x => ?_
  exact ⟨_, .refl, b', .inr ⟨⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩⟩

/-- The method loads the address of the cache again. -/
theorem again (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 316) sp g s)
    (known : (288, 8, sc) ∈ l) :
    CheckedArrives p s fun u => On l cost u.mem ∧ Runs (here + 318) sp g u ∧ u.regs 5 = sc := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have value : readLE s.mem (sp + 288) 8 = sc := b.kept.holds (288, 8, sc) known
  refine from_pc run.pc ?_
  rv_step text 318 run [value]
  exact ⟨b.kept.load 288 (by decide) rfl, _, .refl, b, ⟨rfl, run.stack, run.thread⟩, rfl⟩

/-- The method builds the entry from its arguments and calls the assignment
with the address of the hash in its argument slots. -/
theorem place (b : On (saved sc c cn cc k kn kc link ++ l) cost s.mem) (code : Coded p I start)
    (run : Runs (here + 318) sp g s) (r5 : s.regs 5 = sc)
    (avoid : Segwit.Avoid l [(72, 48)] layout.top)
    (cache : CacheObject p H I start sc M) (jump : Linked p I start assignJump) :
    CheckedArrives p s fun u =>
      On ([(72, 8, c), (80, 8, cn), (88, 8, cc), (96, 8, k), (104, 8, kn), (112, 8, kc)] ++
        (saved sc c cn cc k kn kc link ++ l)) cost u.mem ∧
      Enters btcdRV64MapAssignBase (here + 360) sp g u.mem u ∧ u.regs 10 = mapType ∧
        u.regs 11 = M ∧ u.regs 12 = sp + 256 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have read (off : Nat) (fits : off + 8 ≤ 344) (even : off % 8 = 0) :=
    b.kept.frame.load (off := off) fits even
  rv_step text run [slot% b 296 8 c]
  refine ⟨read 296 (by decide) rfl, ?_⟩
  refine b.put code 72 8 (avoid% avoid 72) (by decide) (fun q => Method.read_word _ _ q)
    fun _ b text => ?_
  rv_step text run [slot% b 304 8 cn]
  refine ⟨read 304 (by decide) rfl, ?_⟩
  refine b.put code 80 8 (avoid% avoid 80) (by decide) (fun q => Method.read_word _ _ q)
    fun _ b text => ?_
  rv_step text run [slot% b 312 8 cc]
  refine ⟨read 312 (by decide) rfl, ?_⟩
  refine b.put code 88 8 (avoid% avoid 88) (by decide) (fun q => Method.read_word _ _ q)
    fun _ b text => ?_
  rv_step text run [slot% b 320 8 k]
  refine ⟨read 320 (by decide) rfl, ?_⟩
  refine b.put code 96 8 (avoid% avoid 96) (by decide) (fun q => Method.read_word _ _ q)
    fun _ b text => ?_
  rv_step text run [slot% b 328 8 kn]
  refine ⟨read 328 (by decide) rfl, ?_⟩
  refine b.put code 104 8 (avoid% avoid 104) (by decide) (fun q => Method.read_word _ _ q)
    fun _ b text => ?_
  rv_step text run [slot% b 336 8 kc]
  refine ⟨read 336 (by decide) rfl, ?_⟩
  refine b.put code 112 8 (avoid% avoid 112) (by decide) (fun q => Method.read_word _ _ q)
    fun _ b text => ?_
  have map := cache.mapNow b.kept.frame
  rv_step text run [r5, map]
  refine ⟨cache.may 0 (by decide) rfl, ?_⟩
  refine from_pc (a := assignJump.1) (by dsimp only; decide) ?_
  refine assign_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b.forget fun q mem => by
    simp only [List.cons_append, List.nil_append, List.mem_cons] at mem ⊢
    tauto, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩

end Add

end BtcLean.Impl.ISA.RV64.SigCache
