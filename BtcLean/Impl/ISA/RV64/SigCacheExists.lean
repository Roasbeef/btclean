import BtcLean.Impl.ISA.RV64.BufferFrame
import BtcLean.Impl.ISA.RV64.BufferKeep
import BtcLean.Impl.ISA.RV64.SigCacheLinked
import BtcLean.Impl.ISA.RV64.SigCacheObject
import BtcLean.Impl.ISA.RV64.SigCacheTools

/-!
  # The method Exists of btcd's signature cache on RV64

  Exists takes the lock of the cache for reading, looks the signature hash up
  and copies the entry to its frame. It releases the lock and compares the key
  and then the signature with its arguments.

  Checked claims:
  * Each block of the method reaches the next call, the next atomic addition or
    the return.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs from_pc)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (quad)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

namespace Exists

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64SigCacheExistsBase

/-- The code of the method. -/
abbrev Coded (p : Permissions) (I : Word → Prop) (start : Memory) : Prop :=
  Linked p I start (here, btcdRV64SigCacheExists)

/-- The frame of the method and its argument slots. -/
abbrev layout : Layout := ⟨144, 88⟩

/-- The saved arguments: the cache, the signature and the key as addresses with
their lengths, the counter of the readers and the return address. -/
abbrev saved (sc c cn k kn link : Word) : Fields :=
  [(88, 8, sc + 16), (184, 8, sc), (192, 8, c), (200, 8, cn), (216, 8, k), (224, 8, kn),
    (0, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link sc M c cn k kn e : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {l : Fields} {w : Nat → Word} {s : State}

local notation "On" => Stage p H layout [] sp g depth I start first

/-- From its entry the method saves its arguments and comes to the addition
that counts it as a reader. -/
theorem invoke (b : On (quad 152 w) cost s.mem) (code : Coded p I start)
    (run : Runs here (sp + word 144) g s) (back : s.regs 1 = link) (r10 : s.regs 10 = sc)
    (r11 : s.regs 11 = c) (r12 : s.regs 12 = cn) (r14 : s.regs 14 = k) (r15 : s.regs 15 = kn)
    (cache : CacheObject p H I start sc M) :
    CheckedArrives p s fun u => On (quad 152 w ++ saved sc c cn k kn link) cost u.mem ∧
      Runs (here + 78) sp g u ∧ u.regs 5 = sc + 16 ∧ u.regs 6 = 1 ∧ u.regs 10 = sc := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  desk_enter code b text run 144 128 back (quad 152 w)
  rv_step text run [r10]
  desk_put code b text 184 sc rfl
  rv_step text run [r11]
  desk_put code b text 192 c rfl
  rv_step text run [r15]
  desk_put code b text 224 kn rfl
  rv_step text run [r14]
  desk_put code b text 216 k rfl
  rv_step text run [r12]
  desk_put code b text 200 cn rfl
  rv_step text run [r10]
  refine ⟨⟨Nat.mod_one _, by simpa using cache.lock.field 0 1 (by decide)⟩, ?_⟩
  desk_put code b text 88 (sc + 16) rfl
  rv_step text 78 run [r10]
  desk_forget b (quad 152 w ++ saved sc c cn k kn link)
  exact ⟨_, .refl, b, ⟨rfl, rfl, run.thread⟩, rfl, rfl, r10⟩

/-- After the addition a negative count means that a writer has the lock, and
the method waits for it. -/
theorem counted (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 82) sp g s)
    (r10 : s.regs 10 = sc) (jump : Linked p I start waitJump) :
    CheckedArrives p s fun u => On l cost u.mem ∧
      (Runs (here + 106) sp g u ∧ u.regs 10 = sc ∨
        Enters btcdRV64SemacquireReadBase (here + 104) sp g u.mem u ∧ u.regs 10 = sc + 12) := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10]
  split_ifs
  · exact ⟨_, .refl, b, .inl ⟨⟨rfl, run.stack, run.thread⟩, r10⟩⟩
  refine from_pc (a := here + 94#64) rfl ?_
  rv_step text run [r10]
  refine from_pc (a := waitJump.1) (by dsimp only; decide) ?_
  refine wait_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, .inr ⟨⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl⟩⟩

/-- After the wait the method loads the address of the cache again. -/
theorem waited (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 104) sp g s)
    (known : (184, 8, sc) ∈ l) :
    CheckedArrives p s fun u => On l cost u.mem ∧ Runs (here + 106) sp g u ∧ u.regs 10 = sc := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have value : readLE s.mem (sp + 184) 8 = sc := b.kept.holds (184, 8, sc) known
  refine from_pc run.pc ?_
  rv_step text 106 run [value]
  exact ⟨b.kept.load 184 (by decide) rfl, _, .refl, b, ⟨rfl, run.stack, run.thread⟩, rfl⟩

/-- Under the lock the method clears a local entry and calls the lookup with
the address of the hash in its argument slots. -/
theorem look (b : On l cost s.mem) (code : Coded p I start) (run : Runs (here + 106) sp g s)
    (r10 : s.regs 10 = sc) (cache : CacheObject p H I start sc M)
    (avoid : Segwit.Avoid l [(96, 48)] layout.top) (jump : Linked p I start findJump) :
    CheckedArrives p s fun u => On l cost u.mem ∧
      Enters btcdRV64MapAccess2Base (here + 150) sp g u.mem u ∧ u.regs 10 = mapType ∧
      u.regs 11 = M ∧ u.regs 12 = sp + 152 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10]
  refine b.lose code 96 8 (avoid.inner 96 8) (by decide) fun _ b text => ?_
  rv_step text run [r10]
  refine b.lose code 104 8 (avoid.inner 104 8) (by decide) fun _ b text => ?_
  rv_step text run [r10]
  refine b.lose code 112 8 (avoid.inner 112 8) (by decide) fun _ b text => ?_
  rv_step text run [r10]
  refine b.lose code 120 8 (avoid.inner 120 8) (by decide) fun _ b text => ?_
  rv_step text run [r10]
  refine b.lose code 128 8 (avoid.inner 128 8) (by decide) fun _ b text => ?_
  rv_step text run [r10]
  refine b.lose code 136 8 (avoid.inner 136 8) (by decide) fun _ b text => ?_
  have map := cache.mapNow b.kept.frame
  rv_step text run [r10, map]
  refine ⟨cache.may 0 (by decide) rfl, ?_⟩
  refine from_pc (a := findJump.1) (by dsimp only; decide) ?_
  refine find_stub.hop jump b.kept.frame fun x => ?_
  exact ⟨_, .refl, b, ⟨⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl⟩

end Exists

end BtcLean.Impl.ISA.RV64.SigCache
