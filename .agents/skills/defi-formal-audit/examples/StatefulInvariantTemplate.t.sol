// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Test} from "forge-std/Test.sol";

/// @title StatefulHandlerTemplate
/// @notice Reusable multi-actor Handler + Ghost Variable template for Pass 2 stateful invariant fuzzing.
///         Adapt actions to your target protocol (deposit, withdraw, swap, borrow, liquidate, transfer, rate/oracle shock).
contract StatefulHandlerTemplate is Test {
    address[3] public actors;

    // Ghost accounting variables (track ground truth independently of protocol storage)
    uint256 public ghostTotalDeposited;
    uint256 public ghostTotalWithdrawn;
    uint256 public ghostTotalFeesAccrued;
    uint256 public ghostActionCount;
    bool public ghostMonotonicityBroken;

    constructor() {
        actors[0] = address(0xA11CE);
        actors[1] = address(0xB0B);
        actors[2] = address(0xCA5E);
    }

    function _actor(uint256 seed) internal view returns (address) {
        return actors[seed % actors.length];
    }

    /// @notice Example bounded action 1: deposit / mint / addLiquidity
    function action_deposit(uint256 actorSeed, uint256 amount) external {
        address user = _actor(actorSeed);
        amount = bound(amount, 1, 1e24);
        vm.startPrank(user);
        // TODO: call target.deposit(amount, user)
        vm.stopPrank();

        ghostTotalDeposited += amount;
        ghostActionCount++;
    }

    /// @notice Example bounded action 2: withdraw / redeem / claim
    function action_withdraw(uint256 actorSeed, uint256 shareFractionBps) external {
        address user = _actor(actorSeed);
        shareFractionBps = bound(shareFractionBps, 1, 10_000);
        // TODO: compute user's current shares * shareFractionBps / 10_000, call target.redeem(...)
        user;
        ghostActionCount++;
    }

    /// @notice Example bounded action 3: external shock (oracle move, interest accrual, donation, time warp)
    function action_shock(uint256 deltaBps, uint256 warpSeconds) external {
        deltaBps = bound(deltaBps, 1, 1000);
        warpSeconds = bound(warpSeconds, 0, 7 days);
        if (warpSeconds > 0) vm.warp(block.timestamp + warpSeconds);
        // TODO: simulate rate/price shock or direct token donation (first-depositor inflation test)
        deltaBps;
        ghostActionCount++;
    }
}

/// @title ProtocolStatefulAuditTemplate
/// @notice Copy into `test/audit/<Protocol>StatefulAudit.t.sol` and run:
///         `forge test --match-contract <Protocol>StatefulAudit -vv`
contract ProtocolStatefulAuditTemplate is Test {
    StatefulHandlerTemplate public handler;

    function setUp() public {
        handler = new StatefulHandlerTemplate();
        targetContract(address(handler));
    }

    /// @notice Core Solvency Invariant: protocol liabilities never exceed backing assets.
    function invariant_ProtocolSolvency() public view {
        // TODO: assertLe(totalLiabilities, actualBackingAssets + DUST_TOLERANCE);
        assertFalse(handler.ghostMonotonicityBroken(), "Monotonicity broken");
    }

    /// @notice Conservation Invariant: sum of actor balances == totalSupply.
    function invariant_SupplyConservation() public view {
        // TODO: assertEq(sumActorBalances, token.totalSupply());
        assertGe(handler.ghostTotalDeposited(), handler.ghostTotalWithdrawn());
    }
}
