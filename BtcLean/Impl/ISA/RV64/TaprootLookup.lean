import BtcLean.Impl.ISA.RV64.TaprootNested
import BtcLean.Impl.ISA.RV64.TaprootProbe

/-!
  # The writer of the nested digest in the btcd BIP341 message on RV64

  The function loads the record of the output and turns the digest into an
  io.Writer. After a miss in the cache it calls the runtime.

  Checked claims:
  * For every valid cache the function continues with a method table of the
    digest and with the record of the output at the index.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o q link ptr cap d : Word}
  {depth e fee cost size i most : Nat} {I : Word → Prop} {start m : Memory} {msg : List UInt8}
  {s : State} {post : State → Prop} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

local notation "Digest" => Nested p H sp g depth I start o ptr cap d
local notation "fields" => (112, 8, d) :: located link q o v kind i start

/-- The method table of the linked digest holds the hash of its type. -/
private theorem typeHash (tab : Mapped btcdRV64HashITabBase btcdRV64HashITab m) :
    readLE m (btcdRV64HashITabBase + 16) 4 = writerAssert.hash :=
  (Text.readText (by decide) tab 16 4 (by decide)).trans (by decide +kernel)

/-- The function loads the record of the output, the cache and the type hash. -/
private theorem locate (h : Digest (here + 1022) fields cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (lt : i < TxRead.count start (v.tx + 32)) :
    CheckedArrives p s fun u =>
      Digest (here + 1402) fields cost msg [] u ∧ u.regs 14 = outRow start v i ∧
        u.regs 10 = btcdRV64TaprootWriterAssertBase ∧
        u.regs 5 = readLE u.mem btcdRV64TaprootWriterAssertBase 8 ∧
        u.regs 7 = readLE u.mem (u.regs 5) 8 ∧ u.regs 6 = writerAssert.hash := by
  refine from_pc h.ready.pc ?_
  have frame := h.ready.locals.frame
  have text := env.code.now frame
  have ex := env.code.1
  dsimp only at text ex
  have stack := h.ready.stack
  have txAt : readLE s.mem (sp + 216) 8 = v.tx := h.ready.know (216, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 224) 8 = v.index := h.ready.know (224, 8, _) (by field_mem)
  have offset : readLE s.mem (sp + 80) 8 = word (8 * i) := h.ready.know (80, 8, _) (by field_mem)
  have count := env.header 40 8 (by decide) (.inr rfl) rfl
  have table := env.header 32 8 (by decide) (.inr rfl) rfl
  have num := env.inputs.number
  have few := env.inputs.tx.outs.1
  have total : (readLE start (v.tx + 40) 8).toNat = TxRead.count start (v.tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  rv_window text ex
  simp only [stack, txAt, indexAt]
  rw [show readLE s.mem (v.tx + 40) 8 = _ from frame.read count.2]
  refine ⟨h.ready.get (by decide), count.1, h.ready.get (by decide), ?_⟩
  rw [ite_eq_right (by rw [decide_eq_true_iff, total, num.1]; omega)]
  rv_window text ex
  have entry := field env.inputs.tx.outs env.inputs.lined.outs (8 * i) 8 (by omega) (.inr rfl)
    (by omega)
  have found : readLE s.mem (readLE start (v.tx + 32) 8 + word (8 * i)) 8 = outRow start v i :=
    frame.read entry.2
  have cell := h.ready.locals.cached btcdRV64TaprootWriterAssertBase (.tail _ (.head _))
  have hash := env.constants (btcdRV64HashITabBase, btcdRV64HashITab) (by simp [constants])
  rw [show here + 7922840#64 = btcdRV64TaprootWriterAssertBase by decide,
    show here + (3179554#64 + -1922) = btcdRV64HashITabBase + 16 by decide,
    show readLE s.mem (v.tx + 32) 8 = _ from frame.read table.2]
  simp only [stack, offset, found, typeHash (hash.now frame)]
  refine ⟨table.1, h.ready.get (by decide), entry.1, ⟨cell.1.1, cell.1.2.1⟩,
    ⟨by decide, hash.1.field 16 4 (by decide)⟩, ⟨cell.2.1.1, cell.2.1.2.1⟩, _, .refl,
    h.goto ⟨rfl, stack, h.ready.thread⟩ rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A hit loads the table, and a miss calls the runtime. -/
private theorem miss (h : Digest (here + 1426) fields cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (key : s.regs 9 = 0) :
    CheckedArrives p s fun u =>
      Digest btcdRV64TypeAssertTrampolineBase ((96, 8, s.regs 14) :: fields) cost msg [] u ∧
        u.regs 1 = here + 1438 ∧ u.regs 10 = s.regs 10 ∧ u.regs 11 = s.regs 11 := by
  refine from_pc h.ready.pc ?_
  have text := env.code.now h.ready.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have stack := h.ready.stack
  rv_window text ex
  simp only [key, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rv_window text ex
  simp only [stack]
  have saved := h.save (t := ⟨here + 1434, s.regs, storeLE 8 s.mem (sp + word 96) (s.regs 14)⟩)
    (b := here + 1434) 96 8 (s.regs 14) (s.regs 14) rfl (of_decide_eq_true rfl) (by decide)
    (by decide) (Scan.read_eight _ _ _) ⟨rfl, stack, h.ready.thread⟩
  refine ⟨h.ready.locals.frame.grant (by change Slot 280 96 8; decide), ?_⟩
  have text := env.code.now saved.ready.locals.frame
  dsimp only at text
  rv_window text ex
  exact ⟨_, .refl, saved.goto ⟨by dsimp only; decide, stack, h.ready.thread⟩ rfl, rfl, rfl, rfl⟩

/-- After the runtime call the function reloads the record. -/
private theorem reload {w : Word} (h : Digest (here + 1438) ((96, 8, w) :: fields) cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Digest (here + 1446) ((96, 8, w) :: fields) cost msg [] u ∧ u.regs 14 = w ∧
        u.regs 10 = s.regs 10 ∧ u.mem = s.mem := by
  refine from_pc h.ready.pc ?_
  have text := env.code.now h.ready.locals.frame
  have ex := env.code.1
  dsimp only at text ex
  have stack := h.ready.stack
  have cell : readLE s.mem (sp + 96) 8 = w := h.ready.know (96, 8, _) (by field_mem)
  rv_window text ex
  simp only [stack, cell]
  exact ⟨h.ready.get (by decide), _, .refl, h.goto ⟨rfl, stack, h.ready.thread⟩ rfl, rfl, rfl, rfl⟩

/-- The function finds or makes the method table. -/
theorem Nested.lookup (h : Digest (here + 1022) fields cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (lt : i < TxRead.count start (v.tx + 32)) (room : cost + fee ≤ H.room start)
    (next : ∀ t, Digest (here + 1446) fields (cost + fee) msg [] t →
      writerAssert.Table p H t.mem (t.regs 10) → t.regs 14 = outRow start v i →
      Served p lib post t) : Served p lib post s := by
  refine .block (locate h env lt) fun t ⟨ht, t14, t10, t5, t7, t6⟩ => ?_
  obtain ⟨-, -, n, probes⟩ := ht.ready.locals.cached _
    (show btcdRV64TaprootWriterAssertBase ∈ writerAssert.cells from .tail _ (.head _))
  rw [← t5, ← t7, ← t6] at probes
  refine .block (from_pc ht.ready.pc (probe (H := H) (env.code.now ht.ready.locals.frame) env.code.1
    n t.regs probes)) fun u ⟨u2, u27, u14, um, route⟩ => ?_
  have stack := u2.trans ht.ready.stack
  have thread := u27.trans ht.ready.thread
  rcases route with ⟨upc, table⟩ | ⟨upc, u9, u10, u11⟩
  · have hu := ht.goto ⟨upc, stack, thread⟩ um
    exact next u (hu.relax (fun _ => id) (Nat.le_add_right _ _)) (by rwa [um]) (u14.trans t14)
  refine .block (miss (ht.goto ⟨upc, stack, thread⟩ um) env u9) fun w ⟨hw, w1, w10, w11⟩ => ?_
  refine hw.hop (hopAssert env.texts) fun x hx regs xm => ?_
  have stack := hx.ready.stack
  refine (env.sha.assertion I start x (hx.enter (code := btcdRV64TypeAssert)
    (env.texts _ (by simp [texts])) env.deep (by decide) ((regs 1 (by decide)).trans w1)
    (by decide)) ?_ ?_ hx.ready.locals.cached (hx.room room)).run
    fun y ⟨ret, table, effect⟩ => ?_
  · rw [regs 10 (by decide), w10, u10, t10]
    exact .tail _ (.head _)
  · exact (regs 11 (by decide)).trans (w11.trans u11)
  rw [stack] at effect
  have hy := hx.slots (rs := [(8, 16)]) (b := here + 1438) effect (of_decide_eq_true rfl)
    (by decide) (by decide) ⟨ret.1.trans ((regs 1 (by decide)).trans w1), ret.2.1.trans stack,
      ret.2.2.trans hx.ready.thread⟩
  refine .block (reload hy env) fun z ⟨hz, z14, z10, zm⟩ => ?_
  exact next z (hz.relax (fun _ => .tail _) (Nat.le_refl _)) (by rwa [z10, zm])
    (z14.trans (u14.trans t14))

end BtcLean.Impl.ISA.RV64.Taproot
