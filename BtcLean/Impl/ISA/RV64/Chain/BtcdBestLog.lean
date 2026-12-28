import BtcLean.Impl.ISA.RV64.Chain.BtcdConnectLogs

/-!
  # The log line of btcd's connectBestChain about another best chain

  Checked claims:
  * `leads_bestLog`: the line has the hash of the new block. It changes only the part of the
    frame for its arguments and one local variable.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {q : Nat → Word} {m : Memory} {sp a t o f : Word}
  {x : BlockHeader} {l : List BlockHeader} {depth : Nat}

/-- The part of the frame that the log line changes. -/
abbrev switchRanges (sp : Word) : List (Word × Nat) := [(sp + 8#64, 48), (sp + 256#64, 8)]

set_option maxRecDepth 65536 in
/-- The line says that the block causes a reorganization. -/
theorem leads_bestLog (rt : Runtime G) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (parts : Linked G.p ConnectPart.image m) (types : BtcdTypes S) (logs : LogTypes S)
    (logger : InfoLogger G S 0xa87720#64 t o f) (deep : G.deep + 512 ≤ depth)
    (now : Now G S ⟨sp, switchRanges sp, 3 * G.fee, m⟩ sp depth (switchRanges sp)
      ((sp, 288) :: (sp + 296#64, 24) :: switchRanges sp) [] (3 * G.fee) m)
    (frame : Owned G.p.readable G.p.writable 8 (sp, 288))
    (spill : Owned G.p.readable G.p.writable 8 (sp + 296#64, 24)) (top : q 2 = sp)
    (thread : q 27 = G.thread) (chain : ChainAt G S a (x :: l))
    (node : readLE m (sp + 304#64) 8 = a) :
    Leads G.p G.lib ⟨0x2e15e2#64, q, m⟩
      (Reached G 0x2e1656#64 sp m (switchRanges sp) (3 * G.fee) fun _ _ => True) := by
  have flag := rt.flag
  have own : Within S.I (0x4bb340#64, 48) := logs.one.own
  have size : readLE S.start 0x4bb340#64 8 = 16#64 := logs.one.read 0 8 16 (by decide)
  have own' : Within S.I (0x4f4000#64, 48) := types.hash.own
  have size' : readLE S.start 0x4f4000#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have shown₃ := logger.shown
  have own₃ := logger.own
  have shown₄ := logger.shown'
  have own₄ := logger.own'
  have methods : readLE S.start 0xa87720#64 8 = t := logger.table
  have object : readLE S.start 0xa87728#64 8 = o := logger.object
  have method := logger.method
  have shown₁ := chain.1.shown
  have own₁ := chain.1.own
  delta switchRanges at now ⊢
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_call rt.newObject _ _ _ 16 8 with q₁ heap ⟨fresh₁, obj₁, zeros⟩
  replace now := now.input (r := (a + 16#64, 32)) (own₁.part (by region))
  go_run
  go_call rt.convTnoptr _ _ _ 32 1 with q₂ heap ⟨fresh₂, obj₂, copy⟩
  go_run
  go_meet 0x2e162c [13, 10] with q₃ heap
  go_run
  rw [even_target _ logger.even]
  go_call logger.call _ _ _ [(q₂ 10, 32)] 1 with v heap ⟨⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    interval_cases i
    simp only [Nat.mul_zero, Nat.zero_add, readMemory, BitVec.add_zero]
    exact .inl (.hash obj₂.toShown (by region))
  exact now.reached (fun _ _ => rfl) (by assumption) (by assumption) trivial

end BtcLean.Impl.ISA.RV64.Chain
