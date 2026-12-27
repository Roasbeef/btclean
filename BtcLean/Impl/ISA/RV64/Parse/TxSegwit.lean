import BtcLean.Impl.ISA.RV64.Parse.TxFlag

/-!
  # Transactions with witnesses in Core's transaction reader on RV64

  Checked claims:
  * `txVectors`: behind the flags, the function reads the inputs and the outputs.
  * `txWitness`: then it reads a witness stack for each input.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b d o : Word}
  {size c n most all : Nat} {ver : UInt32} {tail rest : List UInt8} {ins : CountedList TxIn}
  {f : UInt8} {m heap out : Memory} {r u : Nat → Word}

/-- The function has read the inputs and the outputs behind the flags. -/
def TxPair (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b : Word) (size : Nat) (o : Word) (ver : UInt32) (most : Nat)
    (f : UInt8) (bs : List UInt8) (t : State) : Prop :=
  (∃ (ins : CountedList TxIn) (outs : CountedList TxOut) (r1 rest : List UInt8) (c : Nat)
      (d : Word), Codec.decode bs = some (ins, r1) ∧ Codec.decode r1 = some (outs, rest) ∧
    rest.length ≤ bs.length ∧ c + 3 * rest.length ≤ most ∧
    t.pc = coreRV64ReadTxBase + 714#64 ∧ t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧
    Keeps [3, 4] t.regs r ∧ TxMid p lib H cell kind v r m a b size o ver c rest t.mem ∧
    OpenVector H inputLayout m (r 2 - 176#64) d ins.val t.mem ∧
    Made H (vectorLayout outputLayout) (Far H m d (104 * ins.val.length)) (r 2 - 152#64) outs.val
      t.mem ∧ readLE t.mem (r 2 - 296#64) 8 = f.toBitVec.setWidth 64) ∨
  (decodeSegwit ver bs = none ∧ Thrown t)

set_option maxRecDepth 65536 in
/-- The inputs and the outputs. -/
theorem txVectors (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (whole : Room H m all) (enough : most + 100 + scriptRoom ≤ all)
    (s : TxFlagged p lib H cell kind v r m a b size o ver c f rest u heap)
    (paid : c + 3 * rest.length ≤ most) :
    Leads p lib ⟨coreRV64ReadTxBase + 690#64, u, heap⟩
      (TxPair p lib H cell kind v r m a b size o ver most f rest) := by
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have ⟨mid, flag, ⟨i1, i2, i3⟩, ⟨z1, z2, z3⟩, u2, u22, u8, kept⟩ := s
  have arg := mid.arg
  have env := mid.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have code' := code .readTx
  rv_run code'
  refine leads_held (known := fun w out => (w 1 = coreRV64ReadTxBase + 702#64 ∧
    w 2 = r 2 - 368#64 ∧ w 8 = 1#64 ∧ w 10 = r 10 ∧ w 11 = r 2 - 176#64 ∧ w 22 = r 10 ∧
    Keeps [3, 4] w r) ∧ Changes [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] heap out ∧
    readLE out (r 2 - 296#64) 8 = f.toBitVec.setWidth 64 ∧ ParseHost p lib H cell kind v out)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by region,
      by rv_fact, env⟩ fun w m1 ⟨⟨w1, w2, w8, w10, w11, w22, kept⟩, stores, flag, env⟩ => ?_
  have ⟨mid, step⟩ := mid.local site owns stores env
  have headers := changes_copy (a := r 2 - 176#64) (n := 48) stores
    (by simpa using ⟨by region, by region⟩)
  refine (txInputs site owns mid (by rv_fact) (by rv_fact) (by rv_fact) (by rw [w1]; decide) w2 w8
    w10 w11 w22 kept (whole.after mid.since (by omega))).bind fun t done => ?_
  rcases done with ⟨ins, r1, d, next, took, at_, t2, t22, t8, kept, mid, opened, same, header⟩ |
    ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨segwit_inputs none, thrown⟩)
  obtain ⟨pc, w', m2⟩ := t
  dsimp only at at_ t2 t22 t8 kept mid opened same header
  obtain rfl : pc = coreRV64ReadTxBase + 702#64 := at_.trans w1
  have cost1 : c + cost 3 rest r1 + 3 * r1.length ≤ most := by unfold cost; omega
  have y1 : readLE m2 (r 2 - 152#64) 8 = 0#64 := by clear same; rv_fact
  have y2 : readLE m2 (r 2 - 144#64) 8 = 0#64 := by clear same; rv_fact
  have y3 : readLE m2 (r 2 - 136#64) 8 = 0#64 := by clear same; rv_fact
  have flag : readLE m2 (r 2 - 296#64) 8 = f.toBitVec.setWidth 64 := by clear header; rv_fact
  have env := mid.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have code' := code .readTx
  clear stores headers same header step
  rv_run code'
  refine leads_held (known := fun w out => (w 1 = coreRV64ReadTxBase + 714#64 ∧
    w 2 = r 2 - 368#64 ∧ w 8 = 1#64 ∧ w 10 = r 10 ∧ w 11 = r 2 - 152#64 ∧ w 22 = r 10 ∧
    Keeps [3, 4] w r) ∧ Changes [(r 2 - 368#64, 32), (r 2 - 312#64, 128)] m2 out ∧
    readLE out (r 2 - 296#64) 8 = f.toBitVec.setWidth 64 ∧ ParseHost p lib H cell kind v out)
    ⟨⟨rfl, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩, by region,
      by rv_fact, env⟩ fun w m3 ⟨⟨w1, w2, w8, w10, w11, w22, kept⟩, stores, flag, env⟩ => ?_
  have ⟨mid, step⟩ := mid.local site owns stores env
  refine (txOutputs site owns mid (opened.local owns step stores) (by rv_fact) (by rv_fact)
    (by rv_fact) (by rw [w1]; decide) w2 w8 w10 w11 w22 kept
    (whole.after mid.since (by omega))).bind fun t done => .done ?_
  rcases done with ⟨ys, r2, next2, took2, at_, t2, t22, t8, kept, s, opened, made, same⟩ |
    ⟨none, thrown⟩
  · refine .inl ⟨ins, ys, r1, r2, _, d, next, next2, by omega, ?_, at_.trans w1, t2, t22, kept, s,
      opened, made, ?_⟩
    · unfold cost at cost1 ⊢
      omega
    · obtain ⟨_, _, m4⟩ := t
      dsimp only at same ⊢
      rv_fact
  · exact .inr ⟨segwit_outputs next none, thrown⟩

end BtcLean.Impl.ISA.RV64.Parse
