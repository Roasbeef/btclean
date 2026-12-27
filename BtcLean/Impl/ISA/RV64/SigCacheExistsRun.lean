import BtcLean.Impl.ISA.RV64.BufferAsk
import BtcLean.Impl.ISA.RV64.SigCacheCheck
import BtcLean.Impl.ISA.RV64.SigCacheCompare
import BtcLean.Impl.ISA.RV64.SigCacheContract
import BtcLean.Impl.ISA.RV64.SigCacheFetch
import BtcLean.Impl.ISA.RV64.SigCacheHash
import BtcLean.Impl.ISA.RV64.SigCacheHit

/-!
  # Every run of Exists on RV64

  Exists returns one exactly if the map has an entry for the signature hash
  whose key and signature are those of the arguments. The contract for the
  lookup says that such an entry stands for a check that passes.

  Checked claims:
  * Exists meets the contract `Finds` if the runtime serves the lock and the
    map of the cache.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.Method (Runs)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Taproot (quad words)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigCache (Valid)

set_option maxRecDepth 32768

namespace Exists

variable {p : Permissions} {lib : Library} {H : GoHeap} {d fee depth : Nat} {sc M : Word}
  {I : Word → Prop} {start : Memory} {s : State} {hash sig key : List UInt8}

/-- From the release of the lock to the return the method compares the entry
with its arguments. A nonzero result means that the check passes. -/
theorem judged {sp g c cn k kn link : Word} {D cost : Nat} {m : Memory} {x : Nat → Word} {t : State}
    (b : Stage p H layout [] sp g D I start m (compared x c cn k kn link) cost t.mem)
    (code : ∀ t ∈ existsCodes, Linked p I start t)
    (flag : p.readable vectorFlag ∧ I vectorFlag ∧ start vectorFlag = 0)
    (run : Runs (here + 292) sp g t) (sigLen : cn = word sig.length) (keyLen : kn = word key.length)
    (sigWide : sig.length < 2 ^ 64) (keyWide : key.length < 2 ^ 64)
    (sigSource : Source p H ⟨sp, D, layout.top⟩ m c sig.length)
    (keySource : Source p H ⟨sp, D, layout.top⟩ m k key.length)
    (sigBytes : Stored c sig m) (keyBytes : Stored k key m)
    (hit : t.regs 11 &&& 0xff ≠ 0 → ∃ sig' key', Hit p H sp D m hash x sig' key') :
    Served p lib (fun u => Runs (here + 364) sp g u ∧
      Stage p H layout [] sp g D I start m (compared x c cn k kn link) cost u.mem ∧
        (u.regs 10 &&& 0xff ≠ 0 → Valid hash sig key)) t := by
  have main : Coded p I start := code _ (.head _)
  -- The bytes of a source stay the same.
  have still {q : Memory} {cost : Nat} {a : Word} {bytes : List UInt8}
      (b : Stage p H layout [] sp g D I start m (compared x c cn k kn link) cost q)
      (source : Source p H ⟨sp, D, layout.top⟩ m a bytes.length) (value : Stored a bytes m) :
      Stored a bytes q := fun i hi =>
    (b.same source (fun _ => nofun) i hi).trans (value i hi)
  refine .block (keys b main run) fun t1 ⟨b1, h⟩ => ?_
  rcases h with ⟨_, run1, zero⟩ | ⟨some', h⟩
  · exact .done ⟨run1, b1, fun bad => absurd (by rw [zero]; decide) bad⟩
  obtain ⟨sig', key', hit⟩ := hit some'
  have jump := code (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)
    (by simp [existsCodes])
  have equal := code (btcdRV64MemEqualBase, btcdRV64MemEqual) (by simp [existsCodes])
  -- After the comparison of the keys.
  have rest {u : State} {cost : Nat}
      (b : Stage p H layout [] sp g D I start m (compared x c cn k kn link) cost u.mem)
      (run : Runs (here + 322) sp g u) (good : u.regs 10 &&& 0xff ≠ 0 → key' = key) :
      Served p lib (fun u => Runs (here + 364) sp g u ∧
        Stage p H layout [] sp g D I start m (compared x c cn k kn link) cost u.mem ∧
          (u.regs 10 &&& 0xff ≠ 0 → Valid hash sig key)) u := by
    refine .block (signatures b main run) fun t2 ⟨b2, h⟩ => ?_
    rcases h with ⟨_, run2, zero⟩ | ⟨yes, lens, at2, y10, y11, y12⟩
    · exact .done ⟨run2, b2, fun bad => absurd (by rw [zero]; decide) bad⟩
    have even : sig.length = sig'.length := by
      have eq := congrArg BitVec.toNat (sigLen.symm.trans (lens.trans hit.sigSize))
      have := hit.small.1
      rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
      omega
    refine b2.kept.compare at2 jump equal flag (by decide) y10 y11 (y12.trans hit.sigSize)
      hit.small.1 even hit.sigSource.1 sigSource.1 (still b2 hit.sigSource hit.sigBytes)
      (still b2 sigSource sigBytes) fun t3 run3 bit mem => ?_
    refine .block (last (mem.symm ▸ b2) main run3) fun t4 ⟨b4, run4, same⟩ => .done ⟨run4, b4, ?_⟩
    rw [same, bit]
    split
    · rename_i eq
      exact fun _ => good yes ▸ eq ▸ hit.valid
    exact fun bad => absurd (by decide) bad
  rcases h with ⟨_, run1, zero⟩ | ⟨lens, at1, y10, y11, y12⟩
  · exact rest b1 run1 fun bad => absurd (by rw [zero]; decide) bad
  have even : key.length = key'.length := by
    have eq := congrArg BitVec.toNat (keyLen.symm.trans (lens.trans hit.keySize))
    have := hit.small.2
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    omega
  refine b1.kept.compare at1 jump equal flag (by decide) y10 y11 (y12.trans hit.keySize)
    hit.small.2 even hit.keySource.1 keySource.1 (still b1 hit.keySource hit.keyBytes)
    (still b1 keySource keyBytes) fun t2 run2 bit mem => ?_
  refine rest (mem.symm ▸ b1) run2 fun yes => ?_
  rw [bit] at yes
  by_contra ne
  rw [ite_eq_right ne] at yes
  exact yes (by decide)

/-- Every run of the method with a signature and a key as slices. A nonzero low
byte of the result means that the check passes. -/
theorem run (tools : CacheTools p lib H d fee sc M) (cache : CacheObject p H I start sc M)
    (code : ∀ t ∈ existsCodes, Linked p I start t)
    (flag : p.readable vectorFlag ∧ I vectorFlag ∧ start vectorFlag = 0) (deep : 144 + d ≤ depth)
    (enter : GoEnter p H depth slots here btcdRV64SigCacheExists I start s) (at_ : s.regs 10 = sc)
    (size : hash.length = 32) (value : Stored (s.regs 2 + 8) hash s.mem)
    (sigArg : SliceArg p H ⟨s.regs 2, depth, slots⟩ s.mem (s.regs 11) (s.regs 12) (s.regs 13) sig)
    (keyArg : SliceArg p H ⟨s.regs 2, depth, slots⟩ s.mem (s.regs 14) (s.regs 15) (s.regs 16) key)
    (room : 3 * fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ (t.regs 10 &&& 0xff ≠ 0 → Valid hash sig key) ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, slots - 8)] (3 * fee) s.mem t.mem)
      s := by
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 144)
    (rs := []) enter (show 144 + (depth - 144) ≤ depth by omega) (by decide)
  have main : Coded p I start := code _ (.head _)
  have back : s.regs 2 + 8 = sp + 152 := by
    rw [← down, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have rise : s.regs 2 = sp + word 144 := by rw [← down, BitVec.sub_add_cancel]
  rw [back] at value
  -- The arguments as sources for the frame.
  have sigSource : Source p H ⟨sp, depth - 144, 240⟩ s.mem (s.regs 11) sig.length := by
    have h := sigArg.source.callee enter.frame.held (k := 144) (d := depth - 144) (top := 240)
      (by dsimp only; omega) (show 240 ≤ 144 + 96 by decide)
    rwa [show StackArea.callee ⟨s.regs 2, depth, slots⟩ 144 (depth - 144) 240 =
      ⟨sp, depth - 144, 240⟩ by rw [← down]; rfl] at h
  have keySource : Source p H ⟨sp, depth - 144, 240⟩ s.mem (s.regs 14) key.length := by
    have h := keyArg.source.callee enter.frame.held (k := 144) (d := depth - 144) (top := 240)
      (by dsimp only; omega) (show 240 ≤ 144 + 96 by decide)
    rwa [show StackArea.callee ⟨s.regs 2, depth, slots⟩ 144 (depth - 144) 240 =
      ⟨sp, depth - 144, 240⟩ by rw [← down]; rfl] at h
  -- The return with a result that is right.
  have home {l : Fields} {cost : Nat} {t : State}
      (b : Stage p H layout [] sp (s.regs 27) (depth - 144) I start s.mem l cost t.mem)
      (known : (0, 8, s.regs 1) ∈ l) (run : Runs (here + 364) sp (s.regs 27) t)
      (le : cost ≤ 3 * fee) (good : t.regs 10 &&& 0xff ≠ 0 → Valid hash sig key) :
      Served p lib (fun t => Back s t ∧ (t.regs 10 &&& 0xff ≠ 0 → Valid hash sig key) ∧
        GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, slots - 8)] (3 * fee) s.mem t.mem)
        t := by
    refine .block (leave b main run known enter.even) fun u ⟨run, same, mem⟩ => .done ?_
    have ⟨back, effect⟩ := close ((show u.mem = t.mem from mem) ▸ b.weaken le) run
    exact ⟨back, by rw [same]; exact good, effect⟩
  -- From the lookup on.
  have locked {cost : Nat} {t : State}
      (b : Stage p H layout [] sp (s.regs 27) (depth - 144) I start s.mem
        (quad 152 (words s.mem (sp + word 152)) ++ saved sc (s.regs 11) (s.regs 12) (s.regs 14)
          (s.regs 15) (s.regs 1)) cost t.mem) (le : cost ≤ fee)
      (run : Runs (here + 106) sp (s.regs 27) t) (r10 : t.regs 10 = sc) :
      Served p lib (fun t => Back s t ∧ (t.regs 10 &&& 0xff ≠ 0 → Valid hash sig key) ∧
        GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, slots - 8)] (3 * fee) s.mem t.mem)
        t := by
    refine .block (look b main run r10 cache (of_decide_eq_true rfl)
      (code _ (by simp [existsCodes]))) fun t1 ⟨c1, at1, y10, y11, y12⟩ => ?_
    have left1 := c1.effect.grown.room
    have stack1 := at1.run.stack
    refine c1.ask at1 (tools.find hash size) (code _ (by simp [existsCodes])) (by omega) le_rfl
      (by decide) ⟨y10, y11, by rw [y12, stack1], by
        rw [stack1]
        exact stored_quad c1.kept.holds (fun _ => List.mem_append_left _) size value⟩ (by omega)
      fun t2 run2 ⟨leaves, lined, read, found⟩ => ?_
    have c2 := c1.left at1 leaves (of_decide_eq_true rfl) (by decide)
    rw [stack1] at found
    refine .block (fetch c2.rebase main run2 rfl lined read (of_decide_eq_true rfl))
      fun t3 ⟨run3, x11, x6, x, c3, words⟩ => ?_
    refine .block (copy c3 main run3 x6 (List.mem_append_right _ (.head _))
      (of_decide_eq_true rfl)) fun t4 ⟨c4, run4, w5, w6, w11⟩ => ?_
    have c := c1.effect.grown.room
    refine c4.tally tools.leave (main.part (sub := atomicAdd 31 6 5) 260 (by decide) (by decide)
      (by decide +kernel)) run4 (by decide) (by decide) w6 cache.tally.1 cache.tally.2
      cache.counter cache.shared fun t5 run5 same5 c5 => ?_
    replace run5 : Runs (here + 264) sp (s.regs 27) t5 :=
      ⟨run5.pc.trans (by decide), run5.stack, run5.thread⟩
    -- The words of a found entry.
    have hit (yes : t2.regs 11 &&& 0xff ≠ 0) :
        ∃ sig' key', Hit p H sp (depth - 144) t2.mem hash x sig' key' := by
      obtain ⟨far, sig', key', entry, valid, small⟩ := found yes
      have at_ := words far
      have spot (o i : Nat) : t2.regs 10 + word (o + i) = t2.regs 10 + word o + word i := by
        rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
      have x0 : x 0 = readLE t2.mem (t2.regs 10) 8 := (at_ 0 (by decide)).trans
        (congrArg (readLE t2.mem · 8) (BitVec.add_zero _))
      have x3 : x 3 = readLE t2.mem (t2.regs 10 + 24) 8 := at_ 3 (by decide)
      exact ⟨sig', key', (at_ 1 (by decide)).trans entry.sig.size,
        ((at_ 4 (by decide)).trans (congrArg (readLE t2.mem · 8) (spot 24 8))).trans entry.key.size,
        by rw [x0]; exact Fixed.source c2.kept.frame entry.sig.span,
        by rw [x3]; exact Fixed.source c2.kept.frame entry.key.span,
        by rw [x0]; exact stored_slice entry.sig.bytes,
        by rw [x3]; exact stored_slice entry.key.bytes, valid, small⟩
    have ok : t5.regs 11 = t2.regs 11 := (same5 11 (by decide)).trans (w11.trans x11)
    -- From the comparison on.
    have rest {l : Fields} {cost' : Nat} {u : State}
        (b : Stage p H layout [] sp (s.regs 27) (depth - 144) I start t2.mem l cost' u.mem)
        (sub : ∀ q ∈ compared x (s.regs 11) (s.regs 12) (s.regs 14) (s.regs 15) (s.regs 1), q ∈ l)
        (le : cost' ≤ fee) (run : Runs (here + 292) sp (s.regs 27) u)
        (bit : u.regs 11 &&& 0xff = t2.regs 11 &&& 0xff) :
        Served p lib (fun t => Back s t ∧ (t.regs 10 &&& 0xff ≠ 0 → Valid hash sig key) ∧
          GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, slots - 8)] (3 * fee) s.mem t.mem)
          u := by
      have keep {a : Word} {bytes : List UInt8}
          (source : Source p H ⟨sp, depth - 144, layout.top⟩ s.mem a bytes.length)
          (value : Stored a bytes s.mem) : Stored a bytes t2.mem := fun i hi =>
        (c2.same source (fun _ => nofun) i hi).trans (value i hi)
      refine (judged (b.forget sub) code flag run sigArg.size keyArg.size
        (sigArg.room.1.trans_lt (s.regs 13).isLt) (keyArg.room.1.trans_lt (s.regs 16).isLt)
        (c2.source sigSource) (c2.source keySource)
        (keep sigSource (stored_slice sigArg.bytes)) (keep keySource (stored_slice keyArg.bytes))
        fun yes => hit (bit ▸ yes)).bind fun v ⟨run6, c6, good⟩ => ?_
      exact home (c2.join c6) (by simp) run6 (by omega) good
    refine .block (released (sc := sc) c5 main run5 (by simp) (of_decide_eq_true rfl)
      (code _ (by simp [existsCodes]))) fun t6 h => ?_
    rcases h with ⟨c6, run6, same6⟩ | ⟨c6, at6, w10⟩
    · refine rest c6 ?_ (Nat.zero_le _) run6 (by rw [same6, ok])
      repeat refine List.forall_mem_cons.mpr ⟨by field_mem, ?_⟩
      exact List.forall_mem_nil _
    have left6 := c6.effect.grown.room
    have left2 := c2.effect.grown.room
    refine c6.ask at6 tools.wake (code _ (by simp [existsCodes])) (by omega) (by decide)
      (by decide) w10 (by omega) fun t7 run7 leaves => ?_
    have c7 := c6.left at6 leaves (of_decide_eq_true rfl) (by decide)
    refine .block (woken c7 main run7 (.head _)) fun t8 ⟨c8, run8, w11'⟩ => ?_
    refine rest c8 ?_ (by omega) run8 (by rw [w11', ok, BitVec.and_assoc, BitVec.and_self])
    repeat refine List.forall_mem_cons.mpr ⟨by field_mem, ?_⟩
    exact List.forall_mem_nil _
  refine .block (invoke (b.known 152 (by decide)) main run rfl at_ rfl rfl rfl rfl cache)
    fun t1 ⟨c1, run1, x5, _, x10⟩ => ?_
  refine c1.tally tools.enter (main.part (sub := atomicAdd 31 5 6) 78 (by decide) (by decide)
    (by decide +kernel)) run1 (by decide) (by decide) x5 cache.tally.1 cache.tally.2 cache.counter
    cache.shared fun t2 run2 same c2 => ?_
  replace run2 : Runs (here + 82) sp (s.regs 27) t2 :=
    ⟨run2.pc.trans (by decide), run2.stack, run2.thread⟩
  refine .block (counted c2 main run2 ((same 10 (by decide)).trans x10)
    (code _ (by simp [existsCodes]))) fun t3 ⟨c3, h⟩ => ?_
  rcases h with ⟨run3, x10⟩ | ⟨at3, x10⟩
  · exact locked c3 (Nat.zero_le _) run3 x10
  have left3 := c3.effect.grown.room
  refine c3.ask at3 tools.wait (code _ (by simp [existsCodes])) (by omega) (by decide) (by decide)
    x10 (by omega) fun t4 run4 leaves => ?_
  have c4 := c3.left at3 leaves (of_decide_eq_true rfl) (by decide)
  exact .block (waited c4 main run4 (by simp)) fun t5 ⟨c5, run5, x10⟩ =>
    locked c5 (by omega) run5 x10

end Exists

end BtcLean.Impl.ISA.RV64.SigCache
