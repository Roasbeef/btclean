import BtcLean.Impl.ISA.RV64.Parse.ReadBlock
import BtcLean.Impl.ISA.X86.Parse.HeadBits
import BtcLean.Impl.ISA.X86.Parse.ReadTxs

/-!
  # Core's block reader on x86-64

  Checked claims:
  * `leads_readBlock`: the function that Core uses for blocks from the network
    and from the disk agrees with the decoder of the specification. For valid
    bytes the caller's object represents the block, and every transaction has
    its two hashes. For other bytes the function throws.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Given Since Spells add_sub_cancel_word taken_part)
open BtcLean.Impl.ISA.RV64.Parse (Made PairAt Room StreamAt blockLayout block_none block_some cost
  failRoom header_some made_block scriptRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m heap : Memory} {r u : Nat → Word} {f : Flags}

/-- The outcome of the reader. The block is at the address in RSI. -/
abbrev BlockParsed (H : Heap (UserData p)) (r : Nat → Word) (f : Flags) (m : Memory)
    (fs a b : Word) (size : Nat) (bs : List UInt8) : State → Prop :=
  Parsed H 4 ⟨coreAMD64ReadBlockBase, r, f, m, fs⟩ a b size
    [(a, 32), (r 6, 104), (r 4 - 5112#64, 5120)] bs (Codec.decode (α := BtcLean.Block) bs)
    fun x _ heap => Made H blockLayout (H.taken m) (r 6) x heap

set_option maxRecDepth 65536 in
/-- The block reader of Core agrees with the decoder of the specification. RDI
has the address of the pointer to the constant that allows witness data, RSI the
address of the block and RDX that of the stream. The vector of transactions is
empty at the start. -/
theorem leads_readBlock (env : ParseHost p lib H fs kind v m)
    (site : BlockSite p r (readLE m (r 4) 8) a b size) (owns : BlockOwns H r a b size m)
    (feed : StreamAt (user p) H a b size bs m) (r2 : r 2 = a) (df : Forward r)
    (flag : Given (user p) 1 (r 7, 1)) (yes : readLE m (r 7) 1 = 1#64)
    (first : readLE m (r 6 + 80#64) 8 = 0#64) (last : readLE m (r 6 + 88#64) 8 = 0#64)
    (stop : readLE m (r 6 + 96#64) 8 = 0#64)
    (room : Room H m (4 * bs.length + 200 + scriptRoom)) :
    Leads p lib ⟨coreAMD64ReadBlockBase, r, f, m, fs⟩ (BlockParsed H r f m fs a b size bs) := by
  have low : Room H m (failRoom + 1) := room.less (by unfold scriptRoom; omega)
  have ⟨host, _, _, _, _, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  refine ((((headVersion env rfl site owns feed r2 df low).bind (headRoot site owns low)).bind
    (headTime site owns low)).bind (headBits site owns low)).frozen keep
    |>.bind fun t ⟨step, same⟩ => ?_
  obtain ⟨pc, u, g, m1, fsNow⟩ := t
  rcases step with ⟨mid, at_, fsAt, regs⟩ | ⟨few, thrown⟩
  swap
  · exact .done (.inr ⟨block_none few, thrown⟩)
  dsimp only at at_ fsAt regs mid same
  subst at_ fsNow
  have env := mid.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨u4, u3, u5, u12, dfu, kept⟩ := regs
  have since := mid.since
  have stackIn := since.owned owns.stack
  have objectIn := since.owned owns.object
  have flagged : readLE m1 (r 7) 1 = 1#64 := (flag.first same 1 (by decide)).trans yes
  have gap := apart_fixed flag.fixed stack.write Part.refl Part.refl
  have code' := code .readBlock
  x_run code'
  refine leads_pause (known := fun m2 => Changes [(r 4 - 96#64, 8)] m1 m2 ∧
    readLE m2 (r 4 - 96#64) 8 = 2048600#64 ∧ readLE m2 (r 7) 1 = 1#64 ∧
    ParseHost p lib H fs kind v m2)
    ⟨by region, by x_fact, by x_fact, env⟩ fun m2 ⟨stores, back, flagged, env⟩ => ?_
  have step1 := Since.changes (H := H) stores (by
    simpa using taken_part stackIn (b := r 4 - 96#64) (k := 8) (by region))
  have all : Since H [] [(a, 32), (r 6, 80), (r 4 - 5112#64, 5120)] (0 + 0) m m2 :=
    since.inside step1 (by simpa [Covered] using .inr (.inr (by region)))
  have pointer : readLE m2 (r 4 - 72#64) 8 = r 7 := by
    have := step1.copy (taken_part stackIn (b := r 4 - 72#64) (k := 8) (by region))
      (by simpa using by region)
    have := mid.first
    x_fact
  have empty := all.copy (taken_part owns.object (b := r 6 + 80#64) (k := 24) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have zero : readLE m2 (r 6 + 80#64) 8 = 0#64 ∧ readLE m2 (r 6 + 88#64) 8 = 0#64 ∧
      readLE m2 (r 6 + 96#64) 8 = 0#64 := ⟨by x_fact, by x_fact, by x_fact⟩
  have stack2 := all.owned owns.stack
  have object2 := all.owned owns.object
  have more : ∀ y, H.taken m y → H.taken m2 y := fun y own => all.used y own (by simp [Outside])
  have left : Room H m2 (4 * (bs.drop 80).length + 200 + scriptRoom) :=
    (room.still all).less (by rw [List.length_drop]; omega)
  have feed2 := mid.feed.since step1 (by simpa using by region) (by simpa using by region)
  have pair2 := mid.pair.since step1 (by simpa using by region)
  have frame2 := mid.frame.copied (step1.copy (taken_part stackIn (by region))
    (by simpa using by region))
  have head := mid.text.moved (n := 80)
    (step1.copy (taken_part objectIn (b := r 6) (k := 80) (by region)) (by simpa using by region))
    (by simp)
  have enough := mid.enough
  have call (w : Nat → Word) (g : Flags) (w4 : w 4 = r 4 - 96#64) (w6 : w 6 = r 6 + 80#64)
      (w7 : w 7 = r 4 - 72#64) (dfw : Forward w) (kw : Keeps [13, 14, 15] w r) :
      Leads p lib ⟨coreAMD64ReadTxsBase, w, g, m2, fs⟩ (BlockParsed H r f m fs a b size bs) := by
    have spare : w 4 - 5016#64 = r 4 - 5112#64 := by rw [w4]; bv_omega
    have site' : ReaderSite p w 2048600#64 a b (r 6 + 80#64) size 5016 5024 24 := by
      constructor
      · unfold Canonical; decide
      all_goals try simp only [spare, w7]
      all_goals region
    have owns' : ReaderOwns H w a b (r 6 + 80#64) size 5016 5024 24 m2 := by
      constructor
      · rw [spare]; exact taken_part stack2 (.head (by decide))
      · exact taken_part object2 (by region)
      · exact all.owned owns.stream
      · exact all.owned owns.bytes
      · rw [w7]; exact pair2.taken
    obtain ⟨x, found, _⟩ := header_some enough
    x_read (leads_readTxs (h := r 6 + 80#64) (bs := bs.drop 80) env site' (by rw [w4]; exact back)
        dfw w6 owns' feed2 (by rw [w7]; exact pair2)
        ⟨⟨r 7, by rw [w7]; exact pointer, flag, flagged⟩⟩ zero.1 (by
          rw [BitVec.add_assoc]; exact zero.2.1) (by rw [BitVec.add_assoc]; exact zero.2.2) left)
      or (fun none _ thrown => .inr ⟨by rw [block_some found, none]; rfl, thrown⟩)
      with txs rest q m3 done less same3 step3 feed3 made
    rw [show w 4 + 18446744073709546600#64 = r 4 - 5112#64 by rw [w4]; bv_omega] at step3
    have wide : Part (r 6, 80) (r 6, 104) := .head (by decide)
    have total : Since H [] [(a, 32), (r 6, 104), (r 4 - 5112#64, 5120)]
        (0 + cost 4 (bs.drop 80) rest) m m3 :=
      (all.parts (by simpa using ⟨.inl .refl, .inr (.inl wide), .inr (.inr .refl)⟩)).inside step3
        (by simpa [Covered] using ⟨.inl .refl, .inr (.inl (by region)), .inr (.inr (by region))⟩)
    have there : Spells (r 6) (bs.take 80) m3 := head.moved (n := 80)
      (step3.copy (taken_part object2 wide) (by simpa using ⟨by region, by region, by region⟩))
      (by simp)
    have frame := frame2.copied (step3.copy (taken_part stack2 (b := r 4 - 32#64) (k := 40)
      (by region)) (by simpa using ⟨by region, by region, by region⟩))
    have block := made_block found enough there (made.away more)
    have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
    have ⟨guard, guardFixed, keep, bytes, _⟩ := host
    have ⟨s0, s12, s5, s3, sg⟩ := frame
    have ⟨_, value⟩ := known
    have q4 : q 4 = w 4 + 8#64 := by assumption
    clear made
    have code' := code .readBlock
    x_run code'
    x_run code'
    rw [List.length_drop] at less
    exact parsed_back rfl (by x_fact) (by x_keeps) (by x_fact)
      (by rw [block_some found, done]; rfl) (by omega)
      (total.less (by unfold cost; rw [List.length_drop]; omega)) feed3 block
  refine call _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_keeps)

end BtcLean.Impl.ISA.X86.Parse
