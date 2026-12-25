import BtcLean.Impl.ISA.RV64.CoreLegacyEntry
import BtcLean.Impl.ISA.RV64.CoreLegacyFlow
import BtcLean.Impl.ISA.RV64.CoreLegacySetup

/-!
  # From the prologue to the loops of the RV64 legacy signature hash

  Checked claims:
  * The message starts with the version and the input count.
  * The loops start with the fixed locals in their slots.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (anyoneCanPay)
open BtcLean.Serialize
open CoreSha (Service library saved)
open Core.Sha (Buffered)
open Core.Legacy (inputCount)
open Eval.WitnessHash

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell guard script data tx gp tp dst : Word} {m : Memory}
  {a : Nat → Word} {code : List UInt8} {ext : Bool} {body : TxBody} {i : Nat} {method : UInt8}
  {bytes : List UInt8} {t : State} {post : State → Prop} {rs : List (Word × Nat)}

/-- A service keeps the live registers. -/
theorem Begun.served {g : Nat → Word} {off : Word} (h : Begun sp tx script gp tp i g)
    (pt : Point sp m rs g off t) : Begun sp tx script gp tp i t.regs :=
  h.same fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pt.top.trans h.top.symm
    all_goals exact pt.kept _ (by decide)

/-- The ranges that change while the inputs are counted. -/
def counting : List (Word × Nat) := [below, (mainAt, 104), (24#64, 8)]

/-- The count of the effective inputs is stored and written. -/
theorem countInputs (env : Env p sp t.mem) (pc : t.pc = here + 254)
    (live : Begun sp tx script gp tp i t.regs) (factor : t.regs 18 = 5675921253449092805)
    (pay : t.regs 19 = fullWord method &&& 128#64)
    (object : Core.Legacy.Object p.readable zone sp t.mem tx body) (even : tx.toNat % 8 = 0)
    (valid : i < body.inputs.val.length) (data_ : Buffered t.mem (sp + mainAt) bytes)
    (room : bytes.length < 2 ^ 32)
    (next : ∀ v, v.pc = here + 274 → Begun sp tx script gp tp i v.regs →
      Changes (spots sp counting) t.mem v.mem →
      readLE v.mem (sp + 24#64) 8 = word (inputCount body method.toUInt32) →
      Buffered v.mem (sp + mainAt) (bytes ++
        CompactSize.encode (UInt64.ofNat (inputCount body method.toUInt32))) →
      Served p (library p) post v) : Served p (library p) post t := by
  have few := object.inputCount
  obtain ⟨pc0, r, m⟩ := t
  obtain rfl : pc0 = _ := pc
  have slot (m : Memory) (w : Word) : Changes (spots sp [(24#64, 8)]) m
      (storeLE 8 m (sp + 24#64) w) := spotStore (r := (24#64, 8)) (by simp) (by decide) _ _
  cases one : anyoneCanPay method.toUInt32 with
  | true =>
    have number : inputCount body method.toUInt32 = 1 := by simp [inputCount, one]
    rw [number] at next
    obtain ⟨u, path, call, live, r11⟩ := payAlone env live pay one
    refine .code path (serveCount call env (by decide) r11 data_
      (input := CompactSize.encode (UInt64.ofNat 1)) rfl
      (by have := CompactSize.encode_length_le (UInt64.ofNat 1); omega) fun v pt grown => ?_)
    have env1 := env.within pt.mem (by decide)
    have live := live.served pt
    obtain ⟨pc1, r1, m1⟩ := v
    obtain rfl : pc1 = _ := pt.pc
    obtain ⟨w, path, pc, mem, live⟩ := aloneReady env1 live
    refine .code path (next w pc live ?_ (by rw [mem]; exact Scan.read_eight _ _ _) ?_)
    · rw [mem]
      exact (StackBlock.spots_mono pt.mem (by simp [counting, quiet])).trans
        (StackBlock.spots_mono (slot _ _) (by simp [counting]))
    · rw [mem]
      exact grown.changes (slot _ _) (clearSpot sp mainAt 104 (by decide))
  | false =>
    have number : inputCount body method.toUInt32 = body.inputs.val.length := by
      simp [inputCount, one]
    rw [number] at next
    generalize count : body.inputs.val.length = n at *
    obtain ⟨u, path, call, live, r11, r18⟩ := payAll (n := n) env live pay one factor
      (CoreSpend.first_access object.header.1 even 8 (by decide) (by decide))
      (CoreSpend.field_access object.header.1 even 8#64 8 (by decide) (by decide))
      (count ▸ object.inputGap) few
    have env0 := env.within (slot m (word n)) (by decide)
    refine .code path (serveCount call env0 (by decide) r11
      (data_.changes (slot _ _) (clearSpot sp mainAt 104 (by decide)))
      (input := CompactSize.encode (UInt64.ofNat n)) rfl
      (by have := CompactSize.encode_length_le (UInt64.ofNat n); omega) fun v pt grown => ?_)
    have env1 := env0.within pt.mem (by decide)
    have live := live.served pt
    have r18 := (pt.kept 18 (by decide)).trans r18
    have back := (pt.mem.read (clearSpot sp 24#64 8 (by decide))).trans (Scan.read_eight _ _ _)
    have total := (StackBlock.spots_mono (qs := counting) (slot m (word n))
      (by simp [counting])).trans (StackBlock.spots_mono pt.mem (by simp [counting, quiet]))
    obtain ⟨pc1, r1, m1⟩ := v
    obtain rfl : pc1 = _ := pt.pc
    obtain ⟨w, path, pc, mem, live⟩ := allReady env1 live r18 (by omega) few
    exact .code path (next w pc live (mem ▸ total) (mem ▸ back) (mem ▸ grown))

/-- The ranges that the setup may change. -/
def setting : List (Word × Nat) :=
  [below, (mainAt, 104), (16#64, 8), (24#64, 8), (32#64, 8), (40#64, 8), (64#64, 8), (72#64, 8),
    (140#64, 4)]

/-- The ranges that change after the ANYONECANPAY bit is stored. -/
private def late : List (Word × Nat) :=
  [below, (mainAt, 104), (24#64, 8), (32#64, 8), (40#64, 8), (64#64, 8), (72#64, 8), (140#64, 4)]

/-- The ranges that the last block of the setup changes. -/
private def ending : List (Word × Nat) := [(32#64, 8), (40#64, 8), (64#64, 8), (72#64, 8)]

private theorem started_changes : Changes (spots sp ending) m (started m sp i method) := by
  have one (o w : Word) (m : Memory) (mem : (o, 8) ∈ ending) :
      Changes (spots sp ending) m (storeLE 8 m (sp + o) w) :=
    spotStore (r := (o, 8)) mem (by simp) _ _
  exact (((one 72#64 _ m (by simp [ending])).trans (one 32#64 _ _ (by simp [ending]))).trans
    (one 64#64 _ _ (by simp [ending]))).trans (one 40#64 _ _ (by simp [ending]))

/-- The setup reaches the input loop with an initialized message. -/
theorem loops (rd : Reading p sp cell guard script data code ext t.mem)
    (object : Core.Legacy.Object p.readable zone sp t.mem tx body) (even : tx.toNat % 8 = 0)
    (inputsEven : (readLE t.mem tx 8).toNat % 8 = 0)
    (outputsEven : (readLE t.mem (tx + 24#64) 8).toNat % 8 = 0)
    (valid : i < body.inputs.val.length) (pc : t.pc = here + 166)
    (live : Entered sp tx script dst i a t.regs)
    (full : readLE t.mem (sp + 48#64) 8 = fullWord method)
    (kind : readLE t.mem (sp + 8#64) 8 = fullWord method &&& 31#64)
    (next : ∀ v, Signing p sp cell guard script data tx code ext body i method v.mem →
      Flow sp script tx (a 3) (a 4) i v.mem 0 (Codec.encode body.version ++
        CompactSize.encode (UInt64.ofNat (inputCount body method.toUInt32))) 312 v →
      Changes (spots sp setting) t.mem v.mem → Served p (library p) post v) :
    Served p (library p) post t := by
  have env := rd.env
  obtain ⟨pc0, r, m⟩ := t
  obtain rfl : pc0 = _ := pc
  -- the context
  obtain ⟨u, path, call, begun, r18⟩ := clearSite env live.top live.script live.index live.tx
    live.signed
  have factor := r18.trans live.factor
  have begun : Begun sp tx script (a 3) (a 4) i u.regs :=
    ⟨begun.top, begun.gp.trans live.gp, begun.tp.trans live.tp, begun.script, begun.index,
      begun.hash, begun.tx, begun.signed⟩
  have wipe := wiped_changes m sp
  have env0 := env.within wipe (by decide)
  refine .code path (serveConstruct call env0 (by decide) fun c pt empty => ?_)
  have total0 : Changes (spots sp quiet) m c.mem :=
    (StackBlock.spots_mono wipe (by simp [quiet])).trans pt.mem
  have env1 := env.within total0 (by decide)
  have factor := (pt.kept 18 (by decide)).trans factor
  have begun := begun.served pt
  have full1 := (total0.read (clearSpot sp 48#64 8 (by decide))).trans full
  have obj1 := object.after total0 (by decide)
  obtain ⟨pc1, r1, m1⟩ := c
  obtain rfl : pc1 = _ := pt.pc
  -- the version
  obtain ⟨u, path, call, begun, r18, r19, r11, r12⟩ := versionSite env1 begun full1
    (CoreSpend.field_access object.header.1 even 48#64 4 (by decide) (by decide))
  dsimp only at *
  have factor := r18.trans factor
  have low (m : Memory) (w : Word) : Changes (spots sp [(140#64, 4)]) m
      (storeLE 4 m (sp + 140#64) w) := spotStore (r := (140#64, 4)) (by simp) (by decide) _ _
  have high (m : Memory) (w : Word) : Changes (spots sp [(16#64, 8)]) m
      (storeLE 8 m (sp + 16#64) w) := spotStore (r := (16#64, 8)) (by simp) (by decide) _ _
  have env2 := (env1.within (high m1 (fullWord method &&& 128#64)) (by decide)).within
    (low _ (signed (readLE m1 (tx + 48#64) 4))) (by decide)
  refine .code path (serveWrite call env2 (by decide) r11 r12
    ((empty.changes (high _ _) (clearSpot sp mainAt 104 (by decide))).changes (low _ _)
      (clearSpot sp mainAt 104 (by decide)))
    (SerializerWord.read32 (v := body.version) ((stored_field ..).trans obj1.version))
    (env.load 140#64 4 (by decide)) (clearSpot sp 140#64 4 (by decide))
    (show 0 + 4 < 2 ^ 64 by decide) fun e pt2 grown => ?_)
  rw [List.nil_append] at grown
  have step2 : Changes (spots sp late) (storeLE 8 m1 (sp + 16#64) (fullWord method &&& 128#64))
      e.mem := (StackBlock.spots_mono (low _ _) (by simp [late])).trans
    (StackBlock.spots_mono pt2.mem (by simp [late, quiet]))
  have total1 : Changes (spots sp setting) m e.mem :=
    ((StackBlock.spots_mono total0 (by simp [setting, quiet])).trans
      (StackBlock.spots_mono (high _ _) (by simp [setting]))).trans
      (StackBlock.spots_mono step2 (by simp [late, setting]))
  -- the input count
  refine countInputs (env.within total1 (by decide)) pt2.pc (begun.served pt2)
    ((pt2.kept 18 (by decide)).trans factor) ((pt2.kept 19 (by decide)).trans r19)
    (object.after total1 (by decide)) even valid grown (show 4 < 2 ^ 32 by decide)
    fun z pc3 begun step3 number grown => ?_
  have total2 := total1.trans (StackBlock.spots_mono (qs := setting) step3
    (by simp [counting, setting]))
  obtain ⟨pc4, r4, m4⟩ := z
  obtain rfl : pc4 = _ := pc3
  -- the loop registers
  obtain ⟨w, path, pc5, mem, live⟩ := loopSite (method := method) (env.within total2 (by decide))
    begun ((total2.read (clearSpot sp 8#64 8 (by decide))).trans kind)
  have ended : Changes (spots sp ending) m4 w.mem := mem ▸ started_changes
  have steps := (step2.trans (StackBlock.spots_mono (qs := late) step3
    (by simp [counting, late]))).trans (StackBlock.spots_mono ended (by simp [ending, late]))
  have total := total2.trans (StackBlock.spots_mono (qs := setting) ended
    (by simp [ending, setting]))
  have slots : Locals w.mem sp i (inputCount body method.toUInt32) method := {
    kind := (total.read (clearSpot sp _ _ (by decide))).trans kind
    pay := (steps.read (clearSpot sp _ _ (by decide))).trans (Scan.read_eight _ _ _)
    count := (ended.read (clearSpot sp _ _ (by decide))).trans number
    number := by
      rw [mem, started, X86.StackReads.skip _ _ (by decide), X86.StackReads.skip _ _ (by decide)]
      exact Scan.read_eight _ _ _
    mode := by rw [mem]; exact Scan.read_eight _ _ _
    sequence := by
      rw [mem, started, X86.StackReads.skip _ _ (by decide)]
      exact Scan.read_eight _ _ _
    row := by
      rw [mem, started, X86.StackReads.skip _ _ (by decide), X86.StackReads.skip _ _ (by decide),
        X86.StackReads.skip _ _ (by decide)]
      exact Scan.read_eight _ _ _ }
  refine .code path (next w ⟨rd.after total (by decide), object.after total (by decide), even, ?_,
    ?_, slots, valid⟩ ⟨pc5, live, .refl, grown.changes ended
      (clearSpot sp mainAt 104 (by decide))⟩ total)
  · exact ((object.header.head 8 (by decide)).keep total (by decide)) ▸ inputsEven
  · exact ((object.header.field 24 8 (by decide)).keep total (by decide)) ▸ outputsEven

end BtcLean.Impl.ISA.RV64.CoreLegacy
