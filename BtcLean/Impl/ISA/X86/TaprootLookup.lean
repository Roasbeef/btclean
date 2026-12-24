import BtcLean.Impl.ISA.X86.TaprootNested
import BtcLean.Impl.ISA.X86.TaprootProbe

/-!
  # The writer of the nested digest in the btcd BIP341 message on x86-64

  The function loads the record of the output and turns the digest into an
  io.Writer. After a miss in the cache it calls the runtime.

  Checked claims:
  * For every valid cache the function continues with a method table of the
    digest and with the record of the output at the index.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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
private theorem typeHash (tab : Mapped btcdAMD64HashITabBase btcdAMD64HashITab m) :
    ((readLE m (btcdAMD64HashITabBase + 16) 4).truncate 32).zeroExtend 64 = writerAssert.hash := by
  rw [show readLE m (btcdAMD64HashITabBase + 16) 4 = _ from
    BtcLean.Impl.Btcd.RiscV.Text.readText (by decide) tab 16 4 (by decide)]
  decide +kernel

/-- The function loads the record of the output, the cache and the type hash. -/
private theorem locate (h : Digest (Runs (here + 1478) sp g) fields cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (lt : i < TxRead.count start (v.tx + 32)) :
    CheckedArrives p s fun u =>
      Digest (Runs (here + 1943) sp g) fields cost msg [] u ∧ u.regs 6 = outRow start v i ∧
        u.regs 2 = readLE u.mem btcdAMD64TaprootWriterAssertBase 8 ∧
        u.regs 8 = readLE u.mem (u.regs 2) 8 ∧ u.regs 9 = writerAssert.hash := by
  refine from_pc h.ready.run.pc ?_
  have frame := h.ready.locals.frame
  have text := env.code.now frame
  have ex := env.code.1
  have run := h.ready.run
  dsimp only at text ex
  have txAt : readLE s.mem (sp + 232) 8 = v.tx := h.ready.know (232, 8, _) (by field_mem)
  have indexAt : readLE s.mem (sp + 240) 8 = v.index := h.ready.know (240, 8, _) (by field_mem)
  have count := env.header 40 8 (by decide)
  have table := env.header 32 8 (by decide)
  have num := env.inputs.number
  have few := env.inputs.tx.outs.1
  have total : (readLE start (v.tx + 40) 8).toNat = TxRead.count start (v.tx + 32) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  x86_block text
  simp only [zeroAdd, run.stack, txAt, indexAt]
  rw [show readLE s.mem (v.tx + 40) 8 = _ from frame.read count.2]
  refine ⟨h.ready.get env.user (by decide), count.1, h.ready.get env.user (by decide), ?_⟩
  rw [ite_eq_right (by rw [Bool.not_eq_true', decide_eq_false_iff_not, total, num.1]; omega)]
  x86_block text 1943
  simp only [zeroAdd, addZero]
  rw [show readLE s.mem (v.tx + 32) 8 = _ from frame.read table.2]
  have shift : v.index <<< 3 = word (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, num.1, word, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq]
    omega
  rw [shift]
  have entry := field env.user env.inputs.tx.outs (8 * i) 8 (by omega)
  have found : readLE s.mem (readLE start (v.tx + 32) 8 + word (8 * i)) 8 = outRow start v i :=
    frame.read entry.2
  have cell := h.ready.locals.cached btcdAMD64TaprootWriterAssertBase (.tail _ (.head _))
  have hash := env.constants (btcdAMD64HashITabBase, btcdAMD64HashITab) (by simp [constants])
  simp only [found]
  refine ⟨table.1, entry.1, env.user.read cell.1.2.1, env.user.read cell.2.1.2.1,
    env.user.read (hash.1.field 16 4 (by decide : 16 + 4 ≤ btcdAMD64HashITab.size)),
    by dsimp only; decide, _, .refl, h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl, rfl, rfl, rfl,
    typeHash (hash.now frame)⟩

/-- A miss calls the runtime. -/
private theorem miss (h : Digest (Runs (here + 1979) sp g) fields cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Digest (Calls btcdAMD64TypeAssertBase (here + 1996) sp g) ((96, 8, s.regs 6) :: fields) cost
        msg [] u ∧ u.regs 0 = btcdAMD64TaprootWriterAssertBase ∧ u.regs 3 = s.regs 3 := by
  refine from_pc h.ready.run.pc ?_
  have text := env.code.now h.ready.locals.frame
  have ex := env.code.1
  have run := h.ready.run
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨grant env.user h.ready.locals.frame (by change 96 + 8 ≤ 272; decide), ?_⟩
  obtain ⟨q, same⟩ : ∃ q, q = storeLE 8 s.mem (sp + word 96) (s.regs 6) := ⟨_, rfl⟩
  have saved := h.save (z := fun _ => True) (t := ⟨here, s.regs, s.flags, q, s.fsBase⟩)
    96 8 (s.regs 6) (s.regs 6) same (of_decide_eq_true rfl) (by decide)
    (by decide) (by rw [same]; exact Scan.read_eight _ _ _) trivial
  change CheckedArrives p ⟨_, _, _, storeLE 8 s.mem (sp + word 96) (s.regs 6), _⟩ _
  rw [← same]
  have text := env.code.now saved.ready.locals.frame
  dsimp only at text
  x86_block text
  simp only [run.stack]
  exact ⟨below env.user saved.ready.locals.frame env.push, by dsimp only; decide, _, .refl,
    saved.asks env.push (show Enters _ _ sp g q _ from enters% run) (by decide),
    by change here + _ = _; decide, rfl⟩

/-- After the runtime call the function reloads the record. -/
private theorem reload {w : Word}
    (h : Digest (Runs (here + 1996) sp g) ((96, 8, w) :: fields) cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    CheckedArrives p s fun u =>
      Digest (Runs (here + 2008) sp g) ((96, 8, w) :: fields) cost msg [] u ∧ u.regs 6 = w ∧
        u.regs 0 = s.regs 0 ∧ u.mem = s.mem := by
  refine from_pc h.ready.run.pc ?_
  have text := env.code.now h.ready.locals.frame
  have ex := env.code.1
  have run := h.ready.run
  dsimp only at text ex
  have cell : readLE s.mem (sp + 96) 8 = w := h.ready.know (96, 8, _) (by field_mem)
  x86_block text 2008
  simp only [zeroAdd, run.stack, cell]
  exact ⟨h.ready.get env.user (by decide), by dsimp only; decide, _, .refl,
    h.goto (run.next rfl ⟨rfl, rfl, rfl, rfl⟩) rfl, rfl, rfl, rfl⟩

/-- The function finds or makes the method table. -/
theorem Nested.lookup (h : Digest (Runs (here + 1478) sp g) fields cost msg [] s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (lt : i < TxRead.count start (v.tx + 32)) (room : cost + fee ≤ H.room start)
    (next : ∀ t, Digest (Runs (here + 2008) sp g) fields (cost + fee) msg [] t →
      writerAssert.Table p H t.mem (t.regs 0) → t.regs 6 = outRow start v i →
      Served p lib post t) : Served p lib post s := by
  refine .block (locate h env lt) fun t ⟨ht, t6, t2, t8, t9⟩ => ?_
  obtain ⟨-, -, n, probes⟩ := ht.ready.locals.cached _
    (show btcdAMD64TaprootWriterAssertBase ∈ writerAssert.cells from .tail _ (.head _))
  rw [← t2, ← t8, ← t9] at probes
  refine .block (from_pc ht.ready.run.pc (probe (H := H) (env.code.now ht.ready.locals.frame)
    env.user env.code.1 n t.regs t.flags t.fsBase probes)) fun u ⟨keep, u6, um, route⟩ => ?_
  rcases route with ⟨upc, table⟩ | ⟨upc, u3⟩
  · have hu := ht.goto (ht.ready.run.next upc keep) um
    exact next u (hu.relax (fun _ => id) (Nat.le_add_right _ _)) (by rwa [um]) (u6.trans t6)
  refine .block (miss (ht.goto (ht.ready.run.next upc keep) um) env) fun x ⟨hx, x0, x3⟩ => ?_
  have frame := hx.ready.locals.frame
  refine (env.sha.assertion I start x (hx.ready.run.enter (code := btcdAMD64TypeAssert) frame
    (env.texts _ (by simp [texts])) env.deep (by decide)) ?_ (x3.trans u3) hx.ready.locals.cached
    (hx.room room)).run fun y ⟨ret, table, effect⟩ => ?_
  · rw [x0]
    exact .tail _ (.head _)
  have effect := hx.ready.run.effect (qs := []) frame env.push effect
  have hy := hx.slots (rs := [(0, 16)]) effect (of_decide_eq_true rfl) (by decide) (by decide)
    (hx.ready.run.back ret)
  refine .block (reload hy env) fun z ⟨hz, z6, z0, zm⟩ => ?_
  exact next z (hz.relax (fun _ => .tail _) (Nat.le_refl _)) (by rwa [z0, zm])
    (z6.trans (u6.trans t6))

end BtcLean.Impl.ISA.X86.Taproot
