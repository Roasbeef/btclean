import BtcLean.Impl.ISA.RV64.Parse.BlockLayout
import BtcLean.Impl.ISA.RV64.Parse.HeadBits
import BtcLean.Impl.ISA.RV64.Parse.HeadNonce
import BtcLean.Impl.ISA.RV64.Parse.ReadTxs

/-!
  # Core's block reader on RV64

  Checked claims:
  * `leads_readBlock`: the function that Core uses for blocks from the network
    and from the disk agrees with the decoder of the specification. For valid
    bytes the caller's object represents the block, and every transaction has
    its two hashes. For other bytes the function throws.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open CoreSha (Back)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m heap : Memory} {r u : Nat → Word}

/-- The outcome of the reader. The block is at `h`. -/
abbrev BlockParsed (H : Heap (Data p)) (r : Nat → Word) (m : Memory) (a b h : Word) (size : Nat)
    (bs : List UInt8) : State → Prop :=
  Parsed H 4 ⟨coreRV64ReadBlockBase, r, m⟩ a b size
    [(a, 32), (h, 104), (r 2 - 5264#64, 5264)] bs (Codec.decode (α := BtcLean.Block) bs)
    fun x _ heap => Made H blockLayout (H.taken m) h x heap

/-- The decoder of a block without a header. -/
theorem block_none (few : bs.length < 80) : Codec.decode (α := BtcLean.Block) bs = none := by
  change Option.map _ (decodeProd bs) = none
  rw [decodeProd, Option.bind_eq_bind, header_none few]
  rfl

/-- The decoder of a block with a header. -/
theorem block_some {x : BlockHeader} {rest : List UInt8}
    (found : Codec.decode bs = some (x, rest)) : Codec.decode (α := BtcLean.Block) bs =
      (Codec.decode (α := CountedList Tx) rest).map fun y => (⟨x, y.1⟩, y.2) := by
  change Option.map _ (decodeProd bs) = _
  rw [decodeProd, Option.bind_eq_bind, found, Option.bind_some]
  dsimp only
  cases found' : Codec.decode (α := CountedList Tx) rest <;> simp only [Option.bind_eq_bind] <;> rfl

set_option maxRecDepth 65536 in
/-- The store of the nonce and the read of the transactions. -/
theorem blockTxs (site : BlockSite p r a b size) (owns : BlockOwns H r a b size m)
    (flag : Given p 1 (r 10, 1)) (yes : readLE m (r 10) 1 = 1#64)
    (whole : Room H m (4 * bs.length + 200 + scriptRoom))
    (first : readLE m (r 11 + 80#64) 8 = 0#64) (last : readLE m (r 11 + 88#64) 8 = 0#64)
    (stop : readLE m (r 11 + 96#64) 8 = 0#64)
    (s : HeadMid p lib H cell kind v r m a b size bs 76 heap) (t : State) (same : Frozen p m t.mem)
    (w : WordTaken p lib H cell kind v r a b size bs 76 (r 2 - 72#64) 568#64 heap t) :
    Leads p lib t (BlockParsed H r m a b (r 11) size bs) := by
  rcases w with ⟨long, at_, regs, env, step, feed, text⟩ | ⟨few, thrown⟩
  swap
  · exact .done (.inr ⟨block_none few, thrown⟩)
  obtain ⟨pc, u, m1⟩ := t
  dsimp only at at_ regs env step feed text same
  subst at_
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep', bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five⟩ := site
  have ⟨u2, u8, u9, u18, u19, kept⟩ := regs
  have low := step.owned (s.since.owned owns.stack)
  have object1 := step.owned (s.since.owned owns.object)
  have code' := code .readBlock
  rv_run code'
  refine leads_held (known := fun w out => (w 1 = coreRV64ReadBlockBase + 580#64 ∧
    w 10 = r 2 - 120#64 ∧ w 11 = r 11 + 80#64 ∧ HeadRegs r cell a w) ∧
    Changes [(r 11 + 76#64, 4)] m1 out ∧ readLE out (r 10) 1 = readLE m1 (r 10) 1 ∧
    readLE out (r 11 + 76#64) 4 = readLE m1 (r 2 - 72#64) 4 ∧ ParseHost p lib H cell kind v out)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩, by region, by have := flag.shown; have := flag.fixed; rv_fact,
      by rv_fact; exact half_back, env⟩
    fun w m2 ⟨⟨w1, w10, w11, regs⟩, stores, one', arrived, env⟩ => ?_
  have ⟨w2, w8, w9, w18, w19, kept⟩ := regs
  have step1 := Since.changes (H := H) stores (by simpa using taken_part object1 (by region))
  have all : Since H [] [(a, 32), (r 11 + BitVec.ofNat 64 76, 4), (r 2 - 5264#64, 5144),
      (r 2 - 104#64, 48)] (0 + 0) heap m2 :=
    (step.parts (by simpa using ⟨.inl .refl, .inr (.inr (.inr (by region)))⟩)).inside step1
      (by simp [Covered, Part.refl])
  have mid : HeadMid p lib H cell kind v r m a b size bs 80 m2 := s.next site owns (n := 4)
    (by decide) long env all
    (feed.since step1 (by simpa using by region) (by simpa using by region))
    (text.moved (n := 4) (copy_field (by decide) arrived) (by simp))
  have since := mid.since
  have empty := since.copy (taken_part owns.object (b := r 11 + 80#64) (k := 24) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have low2 := since.owned owns.stack
  have object2 := since.owned owns.object
  have spare : w 2 - 5120#64 = r 2 - 5264#64 := by rw [w2]; bv_omega
  have site' : ReaderSite p w a b (r 11 + 80#64) size 5120 24 := by
    constructor
    · rw [w1]; decide
    all_goals try simp only [spare, w10]
    all_goals region
  have owns' : ReaderOwns H w a b (r 11 + 80#64) size 5120 24 m2 := by
    constructor
    · rw [spare]; exact taken_part low2 (.head (by decide))
    · exact taken_part object2 (by region)
    · exact since.owned owns.stream
    · exact since.owned owns.bytes
    · rw [w10]; exact mid.pair.taken
  have flagged : readLE m2 (r 10) 1 = 1#64 := one'.trans ((flag.first same 1 (by decide)).trans yes)
  have head := mid.text
  have frame := mid.frame
  have more : ∀ y, H.taken m y → H.taken m2 y := fun y own => since.used y own (by simp [Outside])
  have left : Room H m2 (4 * (bs.drop 80).length + 200 + scriptRoom) :=
    (whole.still since).less (by rw [List.length_drop]; omega)
  obtain ⟨x, found, _⟩ := header_some mid.enough
  rv_read (leads_readTxs (h := r 11 + 80#64) (bs := bs.drop 80) env site' w11 owns' mid.feed
      (by rw [w10]; exact mid.pair) (by rw [w10]; exact ⟨r 10, mid.first, flag, flagged⟩)
      (by rv_fact) (by rv_fact) (by rv_fact) left)
    or (fun none _ thrown => .inr ⟨by rw [block_some found, none]; rfl, thrown⟩)
    with txs rest q m3 done less same3 step3 feed3 made
  rw [spare] at step3
  have wide : Part (r 11, 80) (r 11, 104) := .head (by decide)
  have total : Since H [] [(a, 32), (r 11, 104), (r 2 - 5264#64, 5264)]
      (0 + cost 4 (bs.drop 80) rest) m m3 :=
    (since.parts (by simpa using ⟨.inl .refl, .inr (.inl wide), .inr (.inr .refl)⟩)).inside step3
      (by simpa [Covered] using ⟨.inl .refl, .inr (.inl (by region)), .inr (.inr (by region))⟩)
  have there : Spells (r 11) (bs.take 80) m3 := head.moved (n := 80)
    (step3.copy (taken_part object2 wide) (by simpa using ⟨by region, by region, by region⟩))
    (by simp)
  have frame := frame.copied (step3.copy (taken_part low2 (b := r 2 - 56#64) (k := 56) (by region))
    (by simpa using ⟨by region, by region, by region⟩))
  have block := made_block found mid.enough there (made.away more)
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep', bytes, _⟩ := host
  have ⟨s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have ⟨_, value⟩ := known
  have enough := mid.enough
  clear made mid
  have code' := code .readBlock
  rv_run code'
  rv_run code'
  rw [List.length_drop] at less
  exact parsed_back link rfl (by simp only [↓readPut]) (by rv_keeps)
    (by rw [block_some found, done]; rfl) (by omega)
    (total.less (by unfold cost; rw [List.length_drop]; omega)) feed3 block

/-- The first 76 bytes of the header. -/
theorem blockHead (env : ParseHost p lib H cell kind v m) (site : BlockSite p r a b size)
    (owns : BlockOwns H r a b size m) (feed : StreamAt p H a b size bs m) (r12 : r 12 = a)
    (left : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreRV64ReadBlockBase, r, m⟩ (BitsTaken p lib H cell kind v r m a b size bs) := by
  refine (headStart env site owns feed r12).bind fun t ⟨at_, ready, mid⟩ => ?_
  obtain ⟨pc, u, m1⟩ := t
  dsimp only at at_ ready mid
  subst at_
  refine (((headVersion site owns mid (left.still mid.since) ready).bind
    (headPrevious site owns left)).bind (headRoot site owns left)).bind fun t step => ?_
  obtain ⟨pc, u, m2⟩ := t
  rcases step with ⟨mid, at_, regs⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at at_ regs mid
  subst at_
  exact (headTime site owns left mid regs).bind (headBits site owns left mid)

/-- The block reader of Core agrees with the decoder of the specification. A0
has the address of the constant that allows witness data, A1 the address of the
block and A2 that of the stream. The vector of transactions is empty at the
start. -/
theorem leads_readBlock (env : ParseHost p lib H cell kind v m) (site : BlockSite p r a b size)
    (owns : BlockOwns H r a b size m) (feed : StreamAt p H a b size bs m) (r12 : r 12 = a)
    (flag : Given p 1 (r 10, 1)) (yes : readLE m (r 10) 1 = 1#64)
    (first : readLE m (r 11 + 80#64) 8 = 0#64) (last : readLE m (r 11 + 88#64) 8 = 0#64)
    (stop : readLE m (r 11 + 96#64) 8 = 0#64)
    (room : Room H m (4 * bs.length + 200 + scriptRoom)) :
    Leads p lib ⟨coreRV64ReadBlockBase, r, m⟩ (BlockParsed H r m a b (r 11) size bs) := by
  have left : Room H m (failRoom + 1) := room.less (by unfold scriptRoom; omega)
  refine ((blockHead env site owns feed r12 left).frozen env.host.keep).bind
    fun t ⟨step, same⟩ => ?_
  obtain ⟨pc, u, m1⟩ := t
  rcases step with ⟨mid, at_, regs, u14, u15⟩ | ⟨few, thrown⟩
  swap
  · exact .done (.inr ⟨block_none few, thrown⟩)
  dsimp only at at_ regs mid u14 u15 same
  subst at_
  exact ((headNonce site owns left mid regs u14 u15).frozen env.host.keep).bind
    fun t ⟨taken, more⟩ =>
      blockTxs site owns flag yes room first last stop mid t (same.trans more) taken

end BtcLean.Impl.ISA.RV64.Parse
