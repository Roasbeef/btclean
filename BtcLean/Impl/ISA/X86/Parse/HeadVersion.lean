import BtcLean.Impl.ISA.RV64.Parse.HeadVersion
import BtcLean.Impl.ISA.X86.Parse.FailHost
import BtcLean.Impl.ISA.X86.Parse.HeadMid
import BtcLean.Impl.ISA.X86.Parse.HeadRegs
import BtcLean.Impl.ISA.X86.Parse.StreamRead

/-!
  # The version and the previous hash of a block on x86-64

  Checked claims:
  * `headVersion`: the function has read the first 36 bytes of the header, or the
    stream was too short and the function has thrown.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since add_sub_cancel_word taken_part)
open BtcLean.Impl.ISA.RV64.Parse (PairAt Room StreamAt failRoom streamLimit takeBytes takeBytes_some
  takeBytes_none word_add copy_field StreamBlock.advance)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b : Word}
  {size k : Nat} {bs : List UInt8} {m heap : Memory} {r u : Nat → Word} {f : Flags}

/-- The function has reached the code at the offset `off` with `k` bytes of the
header, or the stream was too short for them and the function has thrown. -/
def HeadStep (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (bs : List UInt8) (k : Nat)
    (off : Word) (t : State) : Prop :=
  (HeadMid p lib H fs kind v l r m a b size bs k t.mem ∧ t.pc = coreAMD64ReadBlockBase + off ∧
    t.fsBase = fs ∧ HeadRegs r a t.regs) ∨ (bs.length < 80 ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The version and the previous hash. -/
theorem headVersion (env : ParseHost p lib H fs kind v m) (from_ : readLE m (r 4) 8 = l)
    (site : BlockSite p r l a b size) (owns : BlockOwns H r a b size m)
    (feed : StreamAt (user p) H a b size bs m) (r2 : r 2 = a) (df : Forward r)
    (room : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreAMD64ReadBlockBase, r, f, m, fs⟩
      (HeadStep p lib H fs kind v l r m a b size bs 36 120#64) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨⟨streamOwned, data, off, limit⟩, streamTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  change Owned (reads p) (writes p) 8 (a, 32) at streamOwned
  change Shown (reads p) 1 (b, size) at data
  unfold streamLimit at limit
  have ⟨_, value⟩ := known
  have code' := code .readBlock
  x_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun no => by omega) fun _ => ?_
  x_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · x_fail .readBlockThrow using code fail from owns.stack, room
    exact .inr ⟨by omega, thrown⟩
  have long : 4 ≤ bs.length := by omega
  x_run code'
  have finish {w : Nat → Word} {g : Flags} {out : Memory} {j : Nat}
      (env : ParseHost p lib H fs kind v out)
      (stores : Changes [(r 4 - 5112#64, 5120), (a, 32)] m out) (frame : BlockFrame r v l out)
      (first : readLE out (r 4 - 72#64) 8 = r 7) (stream : readLE out (r 4 - 64#64) 8 = a)
      (start : readLE out a 8 = b)
      (last : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (bs.length - 4)))
      (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
      (place : j = pos + 4 ∨ j = 0 ∧ bs.length = 4)
      (w0 : w 0 = readLE m (b + BitVec.ofNat 64 pos) 4) (w3 : w 3 = a) (w4 : w 4 = r 4 - 88#64)
      (w5 : w 5 = r 6) (w12 : w 12 = r 6 + 80#64) (dfw : Forward w)
      (kept : Keeps [13, 14, 15] w r) :
      Leads p lib ⟨coreAMD64ReadBlockBase + 100#64, w, g, out, fs⟩
        (HeadStep p lib H fs kind v l r m a b size bs 36 120#64) := by
    have long : 4 ≤ bs.length := by omega
    have stackOut : H.Owned out (r 4 - 5112#64) 5120 :=
      (Since.changes (H := H) stores (by simpa using ⟨owns.stack, owns.stream⟩)).owned owns.stack
    have step := Since.changes (H := H) stores (by simpa using ⟨owns.stack, owns.stream⟩)
    have feed1 : StreamAt (user p) H a b size (bs.drop 4) out :=
      StreamBlock.advance ⟨streamOwned, data, off, limit⟩ (heap := out) spells fit long
        (step.copy dataTaken (by simpa using ⟨two, off⟩)) (step.owned streamTaken)
        (step.owned dataTaken) start last next place
    have code' := env.code .readBlock
    x_run code'
    refine leads_pause (known := fun m2 => Changes [(r 6, 4), (r 4 - 96#64, 8)] out m2 ∧
      readLE m2 (r 6) 4 = readLE m (b + BitVec.ofNat 64 pos) 4 ∧
      readLE m2 (r 4 - 96#64) 8 = 2048376#64 ∧ ParseHost p lib H fs kind v m2)
      ⟨by region, by
        x_fact
        exact (load_part_32 (s := 0) (by decide) rfl (by decide)).trans (by rw [BitVec.add_zero]),
        by x_fact, env⟩
      fun m2 ⟨stores2, arrived, back, env⟩ => ?_
    have step1 := Since.changes (H := H) stores2 (by
      simpa using ⟨taken_part (step.owned owns.object) (b := r 6) (k := 4) (by region),
        taken_part stackOut (b := r 4 - 96#64) (k := 8) (by region)⟩)
    have feed2 := feed1.since step1 (by simpa using ⟨by region, by region⟩)
      (by simpa using ⟨by region, by region⟩)
    have low2 := step1.owned stackOut
    have object2 := step1.owned (step.owned owns.object)
    have mid : HeadMid p lib H fs kind v l r m a b size bs 4 m2 :=
      { env
        frame := frame.copied (step1.copy (taken_part stackOut (by region))
          (by simpa using ⟨by region, by region⟩))
        feed := feed2
        pair := ⟨(show Owned (reads p) (writes p) 8 (r 4 - 72#64, 16) by region).toShown,
          taken_part low2 (by region), by x_fact⟩
        first := by x_fact
        since := (step.parts (by simpa using ⟨.inr (.inr .refl), .inl .refl⟩)).inside step1
          (by simpa [Covered] using ⟨.inr (.inl (by region)), .inr (.inr (by region))⟩)
        text := (spells.take 4).moved (copy_field (by decide) arrived) (by simp)
        enough := long }
    x_read (leads_streamRead (n := 32) (d := r 6 + 4#64) (host := env.host) (fail := env.fail)
      (code := env.code) (feed := feed2) (stackTaken := taken_part low2 (by x_side))
      (dstTaken := taken_part object2 (by region)) (room := (room.still step).still step1))
      or (fun none _ thrown => .inr ⟨by
        have := takeBytes_none none
        rw [List.length_drop] at this
        omega, thrown⟩)
      with xs rest q m3 found less same step3 feed3 text
    obtain ⟨enough, rfl, rfl⟩ := takeBytes_some found
    rw [List.length_drop] at enough
    have next32 := mid.next site owns (n := 32) (by decide) (by omega) env
      (step3.free.parts (by simpa using ⟨.inl .refl, .inr (.inl .refl), .inr (.inr (by region))⟩))
      feed3 text
    exact .done (.inl ⟨next32, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact,
      by assumption, by
      intro j mem
      refine ((by assumption : Keeps saved q ?before) j ?_).trans ?_
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl
      all_goals first | decide | exact kept _ (by decide)⟩⟩)
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : bs.length = 4 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    x_run code' 100
    refine finish (j := 0) env (by region) (by constructor <;> x_fact) (by x_fact) (by x_fact)
      (by x_fact) ?_ (by x_fact) (.inr ⟨rfl, full⟩) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
    x_fact
    simp [full]
  · x_run code' 100
    refine finish (j := pos + 4) env (by region) (by constructor <;> x_fact) (by x_fact)
      (by x_fact) (by x_fact) ?_ (by x_fact) (.inl rfl) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by x_fact) (by x_keeps)
    rw [show pos + 4 + (bs.length - 4) = pos + bs.length by omega]
    x_fact

end BtcLean.Impl.ISA.X86.Parse
